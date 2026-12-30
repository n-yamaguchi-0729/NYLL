/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCharacterReduction
public import Nyll.GaloisCohomology.ProfiniteIntegers.PadicInverseLimit
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Continuity of the same finite primitive-root action -/

@[expose] public section

namespace JannsenWingberg.CyclotomicMarking

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable (p : ℕ) [Fact p.Prime]
variable [∀ i : ℕ, HasEnoughRootsOfUnity L (p ^ i)]

/-- The actual action on a supplied primitive p^n-th root is continuous
for the Krull topology, with its original automorphism and exponent map. -/
noncomputable def primePowerRootCharacter (n : ℕ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) : Gal(L/K) →ₜ* (ZMod (p ^ n))ˣ where
  toMonoidHom := hζ.autToPow K
  continuous_toFun := by
    have hc := cyclotomicCharacter.continuous p K L
    have hr := (PadicInt.continuous_toZModPow (p := p) n).units_map
      (PadicInt.toZModPow (p := p) n).toMonoidHom
    exact (hr.comp hc).congr fun g =>
      (autToPow_eq_cyclotomicCharacter_reduction p n hζ g).symm

/-- The continuous character has literally the supplied primitive-root action. -/
theorem primePowerRootCharacter_toMonoidHom (n : ℕ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    (primePowerRootCharacter K L p n hζ).toMonoidHom = hζ.autToPow K := rfl

end JannsenWingberg.CyclotomicMarking

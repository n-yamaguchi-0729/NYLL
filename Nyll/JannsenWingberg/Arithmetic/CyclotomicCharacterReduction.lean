/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The finite-root action as a reduction of the actual cyclotomic character -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The exponent on a supplied primitive root is the reduction of the same
Galois automorphism's p-adic cyclotomic character. -/
theorem autToPow_eq_cyclotomicCharacter_reduction (p : ℕ) [Fact p.Prime]
    [∀ i : ℕ, HasEnoughRootsOfUnity L (p ^ i)]
    (n : ℕ) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ n)) (g : Gal(L/K)) :
    hζ.autToPow K g = Units.map (PadicInt.toZModPow n).toMonoidHom
      (cyclotomicCharacter L p g.toRingEquiv) := by
  apply Units.ext
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact (hζ.autToPow_spec K g).trans
    (cyclotomicCharacter.spec p g.toRingEquiv ζ hζ.pow_eq_one)

end JannsenWingberg.CyclotomicMarking

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.FiniteCyclotomicContinuity
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # The actual finite cyclotomic character on a quotient fixing its root -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable (p : ℕ) [Fact p.Prime]
variable [∀ i : ℕ, HasEnoughRootsOfUnity L (p ^ i)]

/-- If the given normal subgroup fixes the supplied primitive root, its
actual finite continuous character descends to that same full quotient.
The value on every representative is the original primitive-root action. -/
theorem exists_primePowerRootCharacter_quotient
    (P : Subgroup Gal(L/K)) [P.Normal] (s : ℕ) (hs : 0 < s)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (hFixed : ∀ g ∈ P, g ζ = ζ) :
    ∃ χ : Gal(L/K) ⧸ P →ₜ* (ZMod (p ^ s))ˣ,
      ∀ g : Gal(L/K), χ (QuotientGroup.mk' P g) = hζ.autToPow K g := by
  let χ₀ : Gal(L/K) →ₜ* (ZMod (p ^ s))ˣ := primePowerRootCharacter K L p s hζ
  have hP : P ≤ χ₀.toMonoidHom.ker := by
    intro g hg
    change hζ.autToPow K g = 1
    apply Units.ext
    apply ZMod.val_injective
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow hs.ne' (Fact.out : p.Prime).one_lt).ne', pow_one]
    exact (hζ.autToPow_spec K g).trans (hFixed g hg)
  refine ⟨ProCGroups.QuotientGroup.liftₜ P χ₀ hP, ?_⟩
  intro g
  exact ProCGroups.QuotientGroup.liftₜ_apply_mk P χ₀ hP g

end JannsenWingberg.CyclotomicMarking

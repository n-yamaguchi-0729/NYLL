/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicImageBound
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A nontrivial finite cyclotomic action in each finite-index wild intersection -/

public section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- Some actual automorphism in the finite-index wild intersection moves a
primitive root at an explicitly bounded finite level. Normality is unnecessary. -/
theorem exists_padicWild_intersection_moved_primitiveRoot (hp2 : 2 < p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Q.IsMaximal]
    (U : Subgroup Gal(Ωp/Kp)) (hU : U.index ≠ 0) :
    ∃ ζ : Ωp, IsPrimitiveRoot ζ (p ^ (U.index + 1)) ∧
      ∃ g ∈ padicWildSubgroup p Q ⊓ U, g ζ ≠ ζ := by
  classical
  have hp : p.Prime := Fact.out
  let : NeZero (p : Kp) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ωp (p ^ (U.index + 1))
  refine ⟨ζ, hζ, ?_⟩
  by_contra h
  have hFix (g : Gal(Ωp/Kp)) (hg : g ∈ padicWildSubgroup p Q ⊓ U) : g ζ = ζ :=
    Classical.byContradiction fun hmove => h ⟨g, hg, hmove⟩
  have hbot : (padicWildSubgroup p Q ⊓ U).map (hζ.autToPow Kp) = ⊥ := by
    apply (Subgroup.map_eq_bot_iff (padicWildSubgroup p Q ⊓ U)).mpr
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply ZMod.val_injective
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow (Nat.succ_ne_zero U.index) hp.one_lt).ne', pow_one]
    exact (hζ.autToPow_spec Kp g).trans (hFix g hg)
  have hCard : Nat.card ((padicWildSubgroup p Q ⊓ U).map (hζ.autToPow Kp)) = 1 :=
    Subgroup.card_eq_one.mpr hbot
  have hBound := padicWild_intersection_primePower_image_bound hp2 Q U hU U.index hζ
  rw [hCard, mul_one] at hBound
  have hBig : U.index < p ^ U.index :=
    U.index.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le U.index)
  exact hBig.not_ge hBound

end JannsenWingberg.CyclotomicMarking

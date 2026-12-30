/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicFixedDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicImageFromDepth

/-! # All higher cyclotomic images of the same actual wild intersection -/

public section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The positive fixed-root depth of the actual finite-index wild intersection
controls its exact image at every higher level, for any primitive root there. -/
theorem exists_padicWild_intersection_depth_images (hp2 : 2 < p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Q.IsMaximal]
    (U : Subgroup Gal(Ωp/Kp)) (hU : U.index ≠ 0) :
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : Ωp, IsPrimitiveRoot ζ (p ^ n) →
        ∀ g ∈ padicWildSubgroup p Q ⊓ U, g ζ = ζ) ∧
      (∃ ζ : Ωp, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        ∃ g ∈ padicWildSubgroup p Q ⊓ U, g ζ ≠ ζ) ∧
      ∀ n (hsn : s + 1 ≤ n) (ζ : Ωp) (hζ : IsPrimitiveRoot ζ (p ^ n)),
        (padicWildSubgroup p Q ⊓ U).map (hζ.autToPow Kp) =
          (ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.le_trans (Nat.le_succ s) hsn))).ker := by
  obtain ⟨s, hs, hFixed, hMoved⟩ := exists_padicWild_intersection_fixed_depth hp2 Q U hU
  refine ⟨s, hs, hFixed, hMoved, ?_⟩
  intro n hsn ζ hζ
  exact image_primePowerAutToPow_eq_kernel_of_fixed_depth hp2
    (padicWildSubgroup p Q ⊓ U) s n hs hsn (hFixed s le_rfl) hMoved hζ

end JannsenWingberg.CyclotomicMarking

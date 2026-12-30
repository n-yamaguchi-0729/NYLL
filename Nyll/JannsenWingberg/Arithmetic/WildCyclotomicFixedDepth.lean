/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicNontriviality
public import Nyll.JannsenWingberg.FiniteAlgebra.CyclotomicFixedDepth

/-! # The actual fixed-root depth of a finite-index wild intersection -/

public section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The original wild subgroup intersected with any finite-index subgroup
has an actual positive fixed-root depth, with a moved root at the next level. -/
theorem exists_padicWild_intersection_fixed_depth (hp2 : 2 < p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Q.IsMaximal]
    (U : Subgroup Gal(Ωp/Kp)) (hU : U.index ≠ 0) :
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : Ωp, IsPrimitiveRoot ζ (p ^ n) →
        ∀ g ∈ padicWildSubgroup p Q ⊓ U, g ζ = ζ) ∧
      ∃ ζ : Ωp, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        ∃ g ∈ padicWildSubgroup p Q ⊓ U, g ζ ≠ ζ := by
  apply exists_primitiveRoot_fixed_depth p (padicWildSubgroup p Q ⊓ U)
  · intro ζ hζ g hg
    exact (IntermediateField.mem_fixedField_iff (padicWildSubgroup p Q) ζ).mp
      (mem_padicWild_fixedField_of_pow_eq_one Q hζ.pow_eq_one) g hg.1
  · obtain ⟨ζ, hζ, hmove⟩ := exists_padicWild_intersection_moved_primitiveRoot hp2 Q U hU
    exact ⟨U.index + 1, ζ, hζ, hmove⟩

end JannsenWingberg.CyclotomicMarking

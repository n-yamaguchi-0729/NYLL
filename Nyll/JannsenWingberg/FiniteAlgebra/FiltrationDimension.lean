/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Dimension of quotients in a finite-dimensional filtration -/

public section

namespace ProCGroups.FiniteAlgebra

open scoped BigOperators

/-- The dimension of a quotient of two subspaces in a descending filtration is the
sum of the intervening graded dimensions. -/
theorem finrank_quotient_eq_sum_filter_grades {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (U : ℕ → Submodule F V) (hU : Antitone U)
    {i j : ℕ} (hij : i ≤ j) :
    Module.finrank F (U i ⧸ (U j).comap (U i).subtype) =
      ∑ k ∈ Finset.Ico i j, Module.finrank F (U k ⧸ (U (k + 1)).comap (U k).subtype) := by
  let d (k : ℕ) := Module.finrank F (U k ⧸ (U (k + 1)).comap (U k).subtype)
  have hGr (a b : ℕ) (hab : a ≤ b) :
      Module.finrank F (U a ⧸ (U b).comap (U a).subtype) + Module.finrank F (U b) =
        Module.finrank F (U a) := by
    have h := Submodule.finrank_quotient_add_finrank ((U b).comap (U a).subtype)
    exact (congrArg (fun m => _ + m)
      (Submodule.comapSubtypeEquivOfLe (hU hab)).finrank_eq.symm).trans h
  have hSum : Module.finrank F (U i) =
      (∑ k ∈ Finset.Ico i j, d k) + Module.finrank F (U j) := by
    induction j, hij using Nat.le_induction with
    | base => rw [Finset.Ico_self, Finset.sum_empty, zero_add]
    | succ j hj ih =>
      have h := hGr j (j + 1) (Nat.le_succ j)
      change d j + Module.finrank F (U (j + 1)) = Module.finrank F (U j) at h
      rw [Finset.sum_Ico_succ_top hj, ih, ← h, add_assoc]
  exact Nat.add_right_cancel ((hGr i j hij).trans hSum)

end ProCGroups.FiniteAlgebra

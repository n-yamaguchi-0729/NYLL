/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Cutting an ordered list of weights

The lower row of the ordered triangulation of a prism is obtained by
keeping an initial segment of the weights and cutting the final weight
to obtain a prescribed total.
-/

@[expose] public section

namespace EtaleHomotopy.Prism

/-- The lower row has the prescribed sum and lies to the left of the
remaining upper row. -/
theorem exists_lower_weights {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ ∑ i, x i) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) ∧ ∑ i, y i = s ∧
      ∀ i j, 0 < y i → y j < x j → i ≤ j := by
  induction n generalizing s with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty] at ht
    refine ⟨x, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, le_antisymm ht hs]
  | succ n ih =>
    rw [Fin.sum_univ_succ] at ht
    by_cases h : s ≤ x 0
    · refine ⟨Fin.cons s (fun _ ↦ 0), ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨hs, h⟩
        | succ i =>
          rw [Fin.cons_succ]
          exact ⟨le_rfl, hx _⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const_zero,
          add_zero]
      · intro i j hi _
        cases i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          rw [Fin.cons_succ] at hi
          exact (lt_irrefl _ hi).elim
    · obtain ⟨y, hy, hy', hy''⟩ :=
        ih (fun i ↦ x i.succ) (fun i ↦ hx i.succ) (s - x 0)
          (sub_nonneg.mpr (le_of_not_ge h)) (by linarith only [ht])
      refine ⟨Fin.cons (x 0) y, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨hx 0, le_rfl⟩
        | succ i =>
          rw [Fin.cons_succ]
          exact hy i
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hy', add_sub_cancel]
      · intro i j hi hj
        cases i using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ i =>
          rw [Fin.cons_succ] at hi
          cases j using Fin.cases with
          | zero => exact (lt_irrefl _ hj).elim
          | succ j =>
            rw [Fin.cons_succ] at hj
            exact Nat.succ_le_succ (hy'' i j hi hj)

end EtaleHomotopy.Prism

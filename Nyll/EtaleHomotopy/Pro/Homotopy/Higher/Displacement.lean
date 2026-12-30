/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Radial

/-!
# A coordinate chart for displacing the center of an attached simplex

Subtract the coordinates of the barycenter and scale by the number
of vertices. A cutoff is one on the central half-simplex and zero
along every proper face. A vector of small coordinate displacements
extends to barycentric coordinates by inserting the compensating sum.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.Higher

open Cell Subdivision

variable {m : ℕ}

/-- The cutoff measuring distance from the attaching locus. -/
def cutoff (x : Simplex m) : ℝ := min 1 (2 * (((m : ℝ) + 1) * leastWeight x))

@[fun_prop]
theorem continuous_cutoff : Continuous (cutoff (m := m)) := by
  unfold cutoff
  fun_prop

theorem cutoff_nonneg (x : Simplex m) : 0 ≤ cutoff x :=
  le_min zero_le_one (mul_nonneg (by norm_num)
    (mul_nonneg (by positivity) (leastWeight_nonneg x)))

theorem cutoff_le (x : Simplex m) : cutoff x ≤ 1 := min_le_left _ _

theorem cutoff_zero {x : Simplex m} (hx : x ∈ rim m) : cutoff x = 0 := by
  unfold cutoff
  rw [leastWeight_zero hx, mul_zero, mul_zero, min_eq_right zero_le_one]

/-- The rescaled coordinates in a neighborhood of the barycenter.
The zeroth coordinate is redundant. -/
def chart (x : Simplex m) (i : Fin m) : ℝ :=
  cutoff x * (((m : ℝ) + 1) * x.weights i.succ - 1)

@[fun_prop]
theorem continuous_chart : Continuous (chart (m := m)) := by
  unfold chart
  fun_prop

theorem chart_zero {x : Simplex m} (hx : x ∈ rim m) : chart x = 0 := by
  funext i
  rw [chart, cutoff_zero hx, zero_mul]
  rfl

/-- The variation of all barycentric coordinates with total sum zero. -/
def balance (v : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cases (- ∑ i, v i) v

theorem balance_succ (v : Fin m → ℝ) (i : Fin m) : balance v i.succ = v i :=
  Fin.cases_succ i

theorem sum_balance (v : Fin m → ℝ) : ∑ i, balance v i = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [balance, Fin.cases_zero, Fin.cases_succ, neg_add_cancel]

@[fun_prop]
theorem continuous_balance : Continuous (balance (m := m)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero =>
    change Continuous (fun v : Fin m → ℝ ↦ - ∑ j, v j)
    fun_prop
  | succ i =>
    simp only [balance_succ]
    exact continuous_apply _

/-- A common tolerance for all the displacements of an `m`-simplex. -/
def tolerance (m : ℕ) : ℝ := (1 / 2) / ((m : ℝ) + 1)

theorem tolerance_pos (m : ℕ) : 0 < tolerance m := by
  unfold tolerance
  positivity

/-- Vectors producing uniformly small variations of all weights. -/
abbrev SmallVector (m : ℕ) := {v : Fin m → ℝ // ∀ i, |balance v i| ≤ 1 / 2}

/-- A sufficiently accurate approximation gives an admissible variation,
including the compensating zeroth coordinate. -/
theorem smallVector_of_dist {a b : Fin m → ℝ} (h : dist a b < tolerance m)
    (i : Fin (m + 1)) : |balance (b - a) i| ≤ 1 / 2 := by
  have h' (j : Fin m) : |(b - a) j| ≤ tolerance m := by
    rw [Pi.sub_apply, ← Real.dist_eq, dist_comm]
    exact (dist_le_pi_dist a b j).trans h.le
  have e : ((m : ℝ) + 1) * tolerance m = 1 / 2 :=
    mul_div_cancel₀ _ (by positivity)
  cases i using Fin.cases with
  | zero =>
    rw [balance, Fin.cases_zero, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ ↦ h' j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (tolerance_pos m).le).trans_eq e
  | succ j =>
    rw [balance_succ]
    exact (h' j).trans ((le_mul_of_one_le_left (tolerance_pos m).le
      (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans_eq e)

end EtaleHomotopy.Higher

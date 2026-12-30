/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Order.Lattice

/-!
# Radial rescaling of a nonnegative vector

Interchanging the maximum coordinate and the sum of coordinates
gives inverse radial maps between a cube and a simplex. Both formulas
use division in the reals, including the value zero at the origin.
-/

@[expose] public section

noncomputable section

open scoped unitInterval

namespace EtaleHomotopy.CellLift.Scale

variable {N : Type} [Fintype N] [Nonempty N] (x : N → ℝ)

/-- Largest coordinate. -/
def peak : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem le_peak (i : N) : x i ≤ peak x := Finset.le_sup' x (Finset.mem_univ i)

theorem exists_peak : ∃ i, peak x = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, hi⟩

theorem peak_mul (a : ℝ) (ha : 0 ≤ a) : peak (fun i ↦ a * x i) = a * peak x := by
  refine le_antisymm (Finset.sup'_le _ _ (fun i _ ↦
    mul_le_mul_of_nonneg_left (le_peak x i) ha)) ?_
  obtain ⟨i, hi⟩ := exists_peak x
  rw [hi]
  exact le_peak (fun i ↦ a * x i) i

/-- Shrink the vector so its sum is its original largest coordinate. -/
def shrink (i : N) : ℝ := peak x / (∑ j, x j) * x i

/-- Expand the vector so its maximum is the original coordinate sum. -/
def expand (i : N) : ℝ := (∑ j, x j) / peak x * x i

variable (hx : ∀ i, 0 ≤ x i)

include hx

theorem peak_nonneg : 0 ≤ peak x := by
  obtain ⟨i, hi⟩ := exists_peak x
  exact (hx i).trans_eq hi.symm

theorem peak_le_sum : peak x ≤ ∑ j, x j := by
  obtain ⟨i, hi⟩ := exists_peak x
  rw [hi]
  exact Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)

omit [Nonempty N] in
theorem sum_nonneg : 0 ≤ ∑ j, x j := Finset.sum_nonneg (fun i _ ↦ hx i)

theorem zero_of_peak (h : peak x = 0) (i : N) : x i = 0 :=
  le_antisymm ((le_peak x i).trans_eq h) (hx i)

theorem zero_of_sum (h : ∑ j, x j = 0) (i : N) : x i = 0 :=
  zero_of_peak x hx (le_antisymm ((peak_le_sum x hx).trans_eq h) (peak_nonneg x hx)) i

theorem shrink_nonneg (i : N) : 0 ≤ shrink x i :=
  mul_nonneg (div_nonneg (peak_nonneg x hx) (sum_nonneg x hx)) (hx i)

theorem expand_nonneg (i : N) : 0 ≤ expand x i :=
  mul_nonneg (div_nonneg (sum_nonneg x hx) (peak_nonneg x hx)) (hx i)

theorem shrink_le (i : N) : shrink x i ≤ x i := by
  rcases (sum_nonneg x hx).eq_or_lt with h | h
  · rw [shrink, zero_of_sum x hx h.symm i, mul_zero]
  · exact mul_le_of_le_one_left (hx i) ((div_le_one h).mpr (peak_le_sum x hx))

theorem sum_shrink : ∑ i, shrink x i = peak x := by
  unfold shrink
  rw [← Finset.mul_sum]
  rcases (sum_nonneg x hx).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact le_antisymm (peak_nonneg x hx) ((peak_le_sum x hx).trans_eq h.symm)
  · exact div_mul_cancel₀ _ h.ne'

theorem peak_expand : peak (expand x) = ∑ i, x i := by
  unfold expand
  rw [peak_mul x _ (div_nonneg (sum_nonneg x hx) (peak_nonneg x hx))]
  rcases (peak_nonneg x hx).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact (Finset.sum_eq_zero (fun i _ ↦ zero_of_peak x hx h.symm i)).symm
  · exact div_mul_cancel₀ _ h.ne'

theorem expand_shrink : expand (shrink x) = x := by
  funext i
  rcases (peak_nonneg x hx).eq_or_lt with h | h
  · rw [expand, shrink, zero_of_peak x hx h.symm i, mul_zero, mul_zero]
  have hs := h.trans_le (peak_le_sum x hx)
  rw [expand, sum_shrink x hx]
  unfold shrink
  rw [peak_mul x _ (div_nonneg h.le hs.le)]
  field_simp

theorem shrink_expand : shrink (expand x) = x := by
  funext i
  rcases (peak_nonneg x hx).eq_or_lt with h | h
  · rw [shrink, expand, zero_of_peak x hx h.symm i, mul_zero, mul_zero]
  have hs := h.trans_le (peak_le_sum x hx)
  rw [shrink, peak_expand x hx]
  unfold expand
  rw [← Finset.mul_sum]
  field_simp

end EtaleHomotopy.CellLift.Scale

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Displacement

/-!
# Face-preserving perturbations of a simplex

Move the point by a small vector with coordinate sum zero, scaled
by the cutoff near the boundary. Hitting the barycenter at the end
would force the initial point to lie in the region where the cutoff
is one, and the perturbation to cancel its chart coordinates exactly.
-/

@[expose] public section

noncomputable section

open Convexity
open scoped unitInterval

namespace EtaleHomotopy.Higher

open Cell Subdivision

variable {m : ℕ}

theorem move_nonneg (x : Simplex m) (v : SmallVector m) (t : I) (i : Fin (m + 1)) :
    0 ≤ x.weights i + t.val * cutoff x * balance v.val i / ((m : ℝ) + 1) := by
  have hv := (abs_le.mp (v.property i)).1
  have hu := mul_le_of_le_one_left (cutoff_nonneg x) t.property.2
  have hw := (min_le_right 1 (2 * (((m : ℝ) + 1) * leastWeight x))).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (leastWeight_le x i) (by positivity)) (by norm_num))
  have hl := mul_le_mul_of_nonneg_left hv (mul_nonneg t.property.1 (cutoff_nonneg x))
  have he : -(x.weights i) ≤ t.val * cutoff x * balance v.val i / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    change cutoff x ≤ _ at hw
    linarith only [hu, hw, hl]
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp he

/-- Move a point of the simplex without crossing the attaching locus. -/
def move (x : Simplex m) (v : SmallVector m) (t : I) : Simplex m where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    x.weights i + t.val * cutoff x * balance v.val i / ((m : ℝ) + 1)
  nonneg i := move_nonneg x v t i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib, sum_weights,
      div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, sum_balance,
      mul_zero, zero_mul, add_zero]

theorem move_weights (x : Simplex m) (v : SmallVector m) (t : I) (i : Fin (m + 1)) :
    (move x v t).weights i =
      x.weights i + t.val * cutoff x * balance v.val i / ((m : ℝ) + 1) := rfl

theorem move_zero (x : Simplex m) (v : SmallVector m) : move x v 0 = x := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  rw [move_weights, Set.Icc.coe_zero, zero_mul, zero_mul, zero_div, add_zero]

theorem move_fixed {x : Simplex m} (hx : x ∈ rim m) (v : SmallVector m) (t : I) :
    move x v t = x := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  rw [move_weights, cutoff_zero hx, mul_zero, zero_mul, zero_div, add_zero]

/-- Joint continuity in the point, perturbation, and time. -/
@[fun_prop]
theorem continuous_move {A : Type*} [TopologicalSpace A] {x : A → Simplex m}
    {v : A → SmallVector m} {t : A → I} (hx : Continuous x) (hv : Continuous v)
    (ht : Continuous t) : Continuous (fun a ↦ move (x a) (v a) (t a)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun a ↦ (move (x a) (v a) (t a)).weights i)
  simp only [move_weights]
  fun_prop

private theorem center {x : Simplex m} (hx : x ∉ punctured m) (i : Fin (m + 1)) :
    ((m : ℝ) + 1) * x.weights i = 1 := by
  have h (j : Fin (m + 1)) (_ : j ∈ Finset.univ) :
      1 ≤ ((m : ℝ) + 1) * x.weights j :=
    (le_of_not_gt hx).trans (mul_le_mul_of_nonneg_left (leastWeight_le _ _) (by positivity))
  refine ((Finset.sum_eq_sum_iff_of_le h).mp ?_ i (Finset.mem_univ i)).symm
  rw [← Finset.mul_sum, sum_weights, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

private theorem hit_center {x : Simplex m} {v : SmallVector m}
    (hx : move x v 1 ∉ punctured m) (i : Fin (m + 1)) :
    ((m : ℝ) + 1) * x.weights i + cutoff x * balance v.val i = 1 := by
  have h := center hx i
  rw [move_weights, Set.Icc.coe_one, one_mul, mul_add, mul_div_cancel₀ _ (by positivity)] at h
  exact h

/-- The displaced point misses the barycenter if the perturbed coordinate map misses zero. -/
theorem move_mem {x : Simplex m} {v : SmallVector m} (h : chart x + v.val ≠ 0) :
    move x v 1 ∈ punctured m := by
  by_contra hx
  have hc : cutoff x = 1 := by
    obtain ⟨i, hi⟩ := exists_leastWeight x
    have hl := (mul_le_mul_of_nonneg_left (abs_le.mp (v.property i)).2 (cutoff_nonneg x)).trans
      (mul_le_of_le_one_left (by norm_num) (cutoff_le x))
    unfold cutoff
    apply min_eq_left
    rw [hi]
    linarith only [hit_center hx i, hl]
  apply h
  funext i
  have he := hit_center hx i.succ
  rw [hc, one_mul, balance_succ] at he
  rw [Pi.add_apply, chart, hc, one_mul, Pi.zero_apply]
  linarith only [he]

end EtaleHomotopy.Higher

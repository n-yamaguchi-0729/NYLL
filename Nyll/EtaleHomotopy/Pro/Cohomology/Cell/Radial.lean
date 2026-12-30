/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Boundary

/-!
# Radial deformation of a punctured simplex

On the complement of the barycenter, subtracting the least weight
from every coordinate and renormalizing projects onto the boundary.
Subtracting a fraction of that weight gives a homotopy through points
of the same open neighborhood, fixing the boundary pointwise.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.Cell

open Subdivision

variable {n : ℕ}

/-- The least barycentric coordinate of a point. -/
def leastWeight (x : Simplex n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x.weights

/-- The least barycentric coordinate is nonnegative. -/
theorem leastWeight_nonneg (x : Simplex n) : 0 ≤ leastWeight x :=
  Finset.le_inf' _ _ fun i _ ↦ StdSimplex.weights_nonneg i

/-- The least barycentric coordinate is no larger than each weight. -/
theorem leastWeight_le (x : Simplex n) (i : Fin (n + 1)) : leastWeight x ≤ x.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The least weight is attained. -/
theorem exists_leastWeight (x : Simplex n) : ∃ i, leastWeight x = x.weights i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.weights
  exact ⟨i, hi⟩

/-- The least weight is continuous. -/
@[fun_prop]
theorem continuous_leastWeight : Continuous (leastWeight (n := n)) := by
  let f : Fin (n + 1) → Simplex n → ℝ := fun i x ↦ x.weights i
  have e : leastWeight = Finset.univ.inf' Finset.univ_nonempty f := by
    funext x
    rw [Finset.inf'_apply]
    rfl
  rw [e]
  refine Continuous.finset_inf' _ fun i _ ↦ ?_
  dsimp only [f]
  fun_prop

/-- The complement of the barycenter, characterized by the least coordinate. -/
def punctured (n : ℕ) : Set (Simplex n) :=
  {x | ((n : ℝ) + 1) * leastWeight x < 1}

/-- The punctured simplex is open. -/
theorem isOpen_punctured (n : ℕ) : IsOpen (punctured n) :=
  isOpen_lt (continuous_const.mul continuous_leastWeight) continuous_const

/-- A point on a face has least weight zero. -/
theorem leastWeight_zero {x : Simplex n} (hx : x ∈ rim n) : leastWeight x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact le_antisymm ((leastWeight_le x i).trans_eq hi) (leastWeight_nonneg x)

/-- The entire boundary is in the punctured simplex. -/
theorem rim_subset_punctured (n : ℕ) : rim n ⊆ punctured n := by
  intro x hx
  change ((n : ℝ) + 1) * leastWeight x < 1
  rw [leastWeight_zero hx, mul_zero]
  exact zero_lt_one

/-- The weight removed from each vertex at time `s`. -/
def offset (x : punctured n) (s : unitInterval) : ℝ := (1 - s.val) * leastWeight x.val

/-- The amount removed is no larger than the smallest original weight. -/
theorem offset_le (x : punctured n) (s : unitInterval) : offset x s ≤ leastWeight x.val :=
  mul_le_of_le_one_left (leastWeight_nonneg _) (sub_le_self _ s.property.1)

/-- The remaining total is strictly positive at every time. -/
theorem denominator_pos (x : punctured n) (s : unitInterval) :
    0 < 1 - ((n : ℝ) + 1) * offset x s :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left (offset_le x s) (by positivity)).trans_lt x.property)

/-- Subtract a fraction of the least weight and renormalize. -/
def radial (x : punctured n) (s : unitInterval) : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    (x.val.weights i - offset x s) / (1 - ((n : ℝ) + 1) * offset x s)
  nonneg i := div_nonneg (sub_nonneg.mpr ((offset_le x s).trans (leastWeight_le _ i)))
    (denominator_pos x s).le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, div_eq_mul_inv,
      ← Finset.sum_mul,
      Finset.sum_sub_distrib, sum_weights, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (denominator_pos x s).ne'

/-- Coordinate formula for radial deformation. -/
theorem radial_weights (x : punctured n) (s : unitInterval) (i : Fin (n + 1)) :
    (radial x s).weights i =
      (x.val.weights i - offset x s) / (1 - ((n : ℝ) + 1) * offset x s) := rfl

/-- The deformation never passes through the barycenter. -/
theorem radial_mem (x : punctured n) (s : unitInterval) : radial x s ∈ punctured n := by
  obtain ⟨i, hi⟩ := exists_leastWeight x.val
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (leastWeight_le (radial x s) i)
    (show 0 ≤ (n : ℝ) + 1 by positivity)) ?_
  rw [radial_weights, ← hi, ← mul_div_assoc, div_lt_iff₀ (denominator_pos x s), one_mul,
    mul_sub]
  exact sub_lt_sub_right x.property _

/-- Time zero gives a point on the boundary. -/
theorem radial_zero (x : punctured n) : radial x 0 ∈ rim n := by
  obtain ⟨i, hi⟩ := exists_leastWeight x.val
  refine ⟨i, ?_⟩
  rw [radial_weights, offset, show (0 : unitInterval).val = 0 from rfl,
    sub_zero, one_mul, hi, sub_self, zero_div]

/-- Time one gives the original point. -/
theorem radial_one (x : punctured n) : radial x 1 = x.val := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  rw [radial_weights, offset, show (1 : unitInterval).val = 1 from rfl,
    sub_self, zero_mul, mul_zero, sub_zero, sub_zero, div_one]

/-- The boundary is fixed at every time. -/
theorem radial_fixed (x : punctured n) (hx : x.val ∈ rim n) (s : unitInterval) :
    radial x s = x.val := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
  rw [radial_weights, offset, leastWeight_zero hx, mul_zero, mul_zero, sub_zero, sub_zero, div_one]

/-- The radial deformation is jointly continuous in the point and in time. -/
theorem continuous_radial (n : ℕ) :
    Continuous (fun z : punctured n × unitInterval ↦ radial z.1 z.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun z : punctured n × unitInterval ↦ (radial z.1 z.2).weights i)
  simp only [radial_weights]
  refine Continuous.div ?_ ?_ (fun z ↦ (denominator_pos z.1 z.2).ne')
  · unfold offset
    fun_prop
  · unfold offset
    fun_prop

end EtaleHomotopy.Cell

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Radial

/-!
# A collar on the simplex cylinder

Project a simplex cylinder to its base and sides while fixing that
subspace. The projection takes an outer collar of the top face onto
its rim. A continuous parameter is zero on the base and sides and
reaches one on the rest of the top face. These two features allow a
second deformation to be inserted without changing any boundary data.
-/

@[expose] public section

noncomputable section

open Convexity
open scoped unitInterval

namespace EtaleHomotopy.CW.Collar

open Cell Subdivision

variable {n : ℕ} (x : Simplex n) (t : I)

/-- The amount of barycentric mass removed by radial projection. -/
def depth : ℝ := min (t.val / 2) (((n : ℝ) + 1) * leastWeight x)

theorem depth_nonneg : 0 ≤ depth x t :=
  le_min (div_nonneg t.property.1 (by norm_num)) (mul_nonneg (by positivity) (leastWeight_nonneg x))

theorem depth_le : depth x t ≤ t.val / 2 := min_le_left _ _

theorem denom_pos : 0 < 1 - depth x t := by
  linarith only [depth_le x t, t.property.2]

@[fun_prop]
theorem continuous_depth : Continuous (fun z : Simplex n × I ↦ depth z.1 z.2) := by
  unfold depth
  fun_prop

/-- Radially expand the simplex coordinate. -/
def space : Simplex n where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    (x.weights i - depth x t / (n + 1)) / (1 - depth x t)
  nonneg i := by
    refine div_nonneg (sub_nonneg.mpr ?_) (denom_pos x t).le
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    rw [mul_comm]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (leastWeight_le x i) (by positivity))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, div_eq_mul_inv,
      ← Finset.sum_mul,
      Finset.sum_sub_distrib, sum_weights, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv,
      mul_div_cancel_left₀ _ (by positivity : (n : ℝ) + 1 ≠ 0), div_self (denom_pos x t).ne']

theorem space_weights (i : Fin (n + 1)) :
    (space x t).weights i = (x.weights i - depth x t / (n + 1)) / (1 - depth x t) := rfl

@[fun_prop]
theorem continuous_space : Continuous (fun z : Simplex n × I ↦ space z.1 z.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun z : Simplex n × I ↦ (space z.1 z.2).weights i)
  simp only [space_weights]
  refine Continuous.div ?_ ?_ (fun z ↦ (denom_pos z.1 z.2).ne') <;> fun_prop

/-- The projected time coordinate stays at the top near its rim. -/
def time : I :=
  ⟨min t.val (2 * (t.val - 2 * depth x t)),
    le_min t.property.1 (by linarith only [depth_le x t]),
    (min_le_left _ _).trans t.property.2⟩

/-- Progress of the second deformation. -/
def progress : I :=
  ⟨min 1 (4 * depth x t), le_min zero_le_one (mul_nonneg (by norm_num)
    (depth_nonneg x t)), min_le_left _ _⟩

@[fun_prop]
theorem continuous_time : Continuous (fun z : Simplex n × I ↦ time z.1 z.2) := by
  unfold time
  fun_prop

@[fun_prop]
theorem continuous_progress : Continuous (fun z : Simplex n × I ↦ progress z.1 z.2) := by
  unfold progress
  fun_prop

theorem fixed (h : t = 0 ∨ x ∈ rim n) :
    space x t = x ∧ time x t = t ∧ progress x t = 0 := by
  have e : depth x t = 0 := by
    refine le_antisymm ?_ (depth_nonneg x t)
    rcases h with rfl | hx
    · rw [depth, Set.Icc.coe_zero, zero_div]
      exact min_le_left _ _
    · rw [depth, leastWeight_zero hx, mul_zero]
      exact min_le_right _ _
  refine ⟨StdSimplex.ext (Finsupp.ext fun i ↦ ?_), Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [space_weights, e, zero_div, sub_zero, sub_zero, div_one]
  · change min _ (2 * (t.val - 2 * depth x t)) = _
    rw [e, mul_zero, sub_zero, min_eq_left (by linarith only [t.property.1])]
  · change min 1 (4 * depth x t) = (0 : ℝ)
    rw [e, mul_zero, min_eq_right zero_le_one]

theorem space_rim (h : depth x t = ((n : ℝ) + 1) * leastWeight x) :
    space x t ∈ rim n := by
  obtain ⟨i, hi⟩ := exists_leastWeight x
  refine ⟨i, ?_⟩
  rw [space_weights, h, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) + 1 ≠ 0),
    hi, sub_self, zero_div]

/-- The projection lands in the base or on a side of the cylinder. -/
theorem lands : time x t = 0 ∨ space x t ∈ rim n := by
  rcases min_choice (t.val / 2) (((n : ℝ) + 1) * leastWeight x) with h | h
  · left
    apply Subtype.ext
    change min t.val (2 * (t.val - 2 * depth x t)) = (0 : ℝ)
    rw [depth, h, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sub_self, mul_zero,
      min_eq_right t.property.1]
  · exact Or.inr (space_rim x t h)

/-- On the top face either the second deformation has finished, or the
projection takes values in the rim of the top face. -/
theorem top : progress x 1 = 1 ∨ time x 1 = 1 ∧ space x 1 ∈ rim n := by
  rcases le_total 1 (4 * depth x 1) with h | h
  · exact Or.inl (Subtype.ext (min_eq_left h))
  have ht : time x 1 = 1 := by
    apply Subtype.ext
    change min 1 (2 * (1 - 2 * depth x 1)) = (1 : ℝ)
    exact min_eq_left (by linarith only [h])
  exact Or.inr ⟨ht, (lands x 1).resolve_left (by rw [ht]; exact one_ne_zero)⟩

end EtaleHomotopy.CW.Collar

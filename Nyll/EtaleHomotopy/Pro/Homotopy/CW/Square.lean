/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Collar

/-!
# The product of a simplex with a homotopy square

Project onto the union of the simplex boundary and three sides of
the square. We subtract the largest common amount compatible with
all boundary conditions, then renormalize the remaining coordinates.
-/

@[expose] public section

noncomputable section

open scoped unitInterval

namespace EtaleHomotopy.CW.Square

open Cell Subdivision

variable {n : ℕ} (x : Simplex n) (z : I × I)

/-- Bottom edge of a square and the two edges parametrizing endpoints. -/
def wall : Set (I × I) := {z | z.1 = 0 ∨ z.2 = 0 ∨ z.2 = 1}

theorem closed_wall : IsClosed wall :=
  (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

/-- Maximum displacement permitted by the wall. -/
def margin : ℝ := min (z.1.val / 4) (min z.2.val (1 - z.2.val))

theorem margin_nonneg : 0 ≤ margin z :=
  le_min (div_nonneg z.1.property.1 (by norm_num))
    (le_min z.2.property.1 (sub_nonneg.mpr z.2.property.2))

theorem margin_le : margin z ≤ z.1.val / 4 := min_le_left _ _

/-- The cylinder height giving this displacement in the simplex. -/
def height : I :=
  ⟨2 * margin z, mul_nonneg (by norm_num) (margin_nonneg z),
    by linarith only [margin_le z, z.1.property.2]⟩

@[fun_prop]
theorem continuous_height : Continuous height := by
  unfold height margin
  fun_prop

/-- Actual displacement, constrained additionally by the simplex. -/
def shift : ℝ := Collar.depth x (height z)

theorem shift_eq : shift x z = min (margin z) (((n : ℝ) + 1) * leastWeight x) := by
  unfold shift Collar.depth height
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem shift_le : shift x z ≤ margin z := by
  rw [shift_eq]
  exact min_le_left _ _

theorem positive : 0 < 1 - 2 * shift x z := by
  linarith only [shift_le x z, margin_le z, z.1.property.2]

@[fun_prop]
theorem continuous_shift : Continuous (fun p : Simplex n × (I × I) ↦ shift p.1 p.2) :=
  Collar.continuous_depth.comp (continuous_fst.prodMk (continuous_height.comp continuous_snd))

/-- Projected square coordinate. -/
def project : I × I :=
  (⟨z.1.val - 4 * shift x z, by linarith only [shift_le x z, margin_le z],
    by linarith only [z.1.property.2, show 0 ≤ shift x z from Collar.depth_nonneg _ _]⟩,
    ⟨(z.2.val - shift x z) / (1 - 2 * shift x z),
      div_nonneg (sub_nonneg.mpr ((shift_le x z).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) (positive x z).le, by
        rw [div_le_iff₀ (positive x z)]
        have h : shift x z ≤ 1 - z.2.val :=
          (shift_le x z).trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith only [h]⟩)

@[fun_prop]
theorem continuous_project : Continuous (fun p : Simplex n × (I × I) ↦ project p.1 p.2) := by
  unfold project
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · fun_prop
  · refine Continuous.div ?_ ?_ (fun p ↦ (positive p.1 p.2).ne') <;> fun_prop

theorem fixed (h : z ∈ wall ∨ x ∈ rim n) :
    Collar.space x (height z) = x ∧ project x z = z := by
  have h' : height z = 0 ∨ x ∈ rim n := by
    refine h.imp_left fun hz ↦ ?_
    have e : margin z = 0 := by
      refine le_antisymm ?_ (margin_nonneg z)
      rcases hz with h | h | h
      · rw [margin, h, Set.Icc.coe_zero, zero_div]
        exact min_le_left _ _
      · rw [margin, h, Set.Icc.coe_zero]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [margin, h, Set.Icc.coe_one, sub_self]
        exact (min_le_right _ _).trans (min_le_right _ _)
    exact Subtype.ext (show 2 * margin z = (0 : ℝ) by rw [e, mul_zero])
  have e : shift x z = 0 := by
    rcases h' with h | h
    · rw [shift, h, Collar.depth, Set.Icc.coe_zero, zero_div,
        min_eq_left (mul_nonneg (by positivity) (leastWeight_nonneg _))]
    · rw [shift, Collar.depth, leastWeight_zero h, mul_zero,
        min_eq_right (div_nonneg (height z).property.1 (by norm_num))]
  refine ⟨(Collar.fixed _ _ h').1, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change z.1.val - 4 * shift x z = _
    rw [e, mul_zero, sub_zero]
  · change (z.2.val - shift x z) / (1 - 2 * shift x z) = _
    rw [e, mul_zero, sub_zero, sub_zero, div_one]

theorem lands : project x z ∈ wall ∨ Collar.space x (height z) ∈ rim n := by
  rcases min_choice (margin z) (((n : ℝ) + 1) * leastWeight x) with h | h
  · have e := (shift_eq x z).trans h
    left
    rcases min_choice (z.1.val / 4) (min z.2.val (1 - z.2.val)) with h' | h'
    · refine Or.inl (Subtype.ext ?_)
      change z.1.val - 4 * shift x z = (0 : ℝ)
      rw [e, margin, h', mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), sub_self]
    right
    rcases min_choice z.2.val (1 - z.2.val) with h'' | h''
    · refine Or.inl (Subtype.ext ?_)
      change (z.2.val - shift x z) / (1 - 2 * shift x z) = (0 : ℝ)
      rw [e, margin, h', h'', sub_self, zero_div]
    · refine Or.inr (Subtype.ext ?_)
      change (z.2.val - shift x z) / (1 - 2 * shift x z) = (1 : ℝ)
      rw [div_eq_iff (positive x z).ne', e, margin, h', h'']
      ring
  · exact Or.inr (Collar.space_rim x (height z) ((shift_eq x z).trans h))

end EtaleHomotopy.CW.Square

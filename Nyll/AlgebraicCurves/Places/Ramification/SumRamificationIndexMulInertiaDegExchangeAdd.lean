/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.SchemeTheory.RingTheory.NormIdentities
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.AlgebraicCurves.Places.Orders.PrescribedOrders

/-! # Ramification sums for two components of a finite base change -/

public section

namespace AlgebraicCurve.Place

/-- A function with a simple zero on the selected branch and order zero on
all other projected branches extracts the contribution of a single component. -/
private theorem component_order {K A B L : Type*} [Field K] [Field A] [Field B] [Field L]
    [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L] [Algebra B L]
    [IsScalarTower K A L] [IsScalarTower K B L] [FiniteDimensional A L]
    [FiniteDimensional B L] [Algebra.IsSeparable B L]
    (x : Place K A) (y : Place K B) (T : Finset (Place K L))
    (branch : ∀ z, z ∈ T ↔ z.restrict A = x ∧ z.restrict B = y)
    {g : A} (nz : g ≠ 0) (one : x.ord g = 1)
    (off : ∀ z ∈ y.fiberOver L, z.restrict A ≠ x → (z.restrict A).ord g = 0) :
    (↑(∑ z ∈ T, z.ramificationIndex A * z.inertiaDeg B) : ℤ) =
      y.ord (Algebra.norm B (algebraMap A L g)) := by
  have nonzero := (map_ne_zero_iff _ (algebraMap A L).injective).mpr nz
  have sub : T ⊆ y.fiberOver L := fun z hz => (mem_fiberOver y).mpr ((branch z).mp hz).2
  rw [ord_norm_eq_sum_fiberOver_of_isSeparable y nonzero, Nat.cast_sum]
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [Nat.cast_mul, z.ord_restrict, ((branch z).mp hz).1, one, mul_one, mul_comm]
  · intro z hz outside
    have ne : z.restrict A ≠ x := fun eq =>
      outside ((branch z).mpr ⟨eq, (mem_fiberOver y).mp hz⟩)
    rw [z.ord_restrict, off z hz ne, mul_zero, mul_zero]

theorem sum_ramificationIndex_mul_inertiaDeg_exchange_add
    {K F F₁ F₂ Z Z' : Type*} [Field K] [Field F] [Field F₁] [Field F₂] [Field Z] [Field Z']
    [Algebra K F] [Algebra K F₁] [Algebra K F₂] [Algebra K Z] [Algebra K Z']
    [Algebra F F₁] [Algebra F F₂] [Algebra F Z] [Algebra F₁ Z] [Algebra F₂ Z]
    [Algebra F Z'] [Algebra F₁ Z'] [Algebra F₂ Z']
    [IsScalarTower K F F₁] [IsScalarTower K F F₂] [IsScalarTower K F Z] [IsScalarTower K F Z']
    [IsScalarTower K F₁ Z] [IsScalarTower K F₂ Z] [IsScalarTower K F₁ Z'] [IsScalarTower K F₂ Z']
    [IsScalarTower F F₁ Z] [IsScalarTower F F₂ Z] [IsScalarTower F F₁ Z'] [IsScalarTower F F₂ Z']
    [FiniteDimensional F F₁] [FiniteDimensional F F₂]
    [FiniteDimensional F₁ Z] [FiniteDimensional F₂ Z] [FiniteDimensional F₁ Z'] [FiniteDimensional
      F₂ Z']
    [CharZero F]
    (hgen : Algebra.adjoin F (Set.range (algebraMap F₁ Z) ∪ Set.range (algebraMap F₂ Z)) = ⊤)
    (hgen' : Algebra.adjoin F (Set.range (algebraMap F₁ Z') ∪ Set.range (algebraMap F₂ Z')) = ⊤)
    (hdeg : Module.finrank F₁ Z + Module.finrank F₁ Z' = Module.finrank F F₂)
    (hne : ∃ (a : F₂) (b : F₁), algebraMap F₂ Z' a = algebraMap F₁ Z' b ∧
      algebraMap F₂ Z a ≠ algebraMap F₁ Z b)
    (w₁ : Place K F₁) (w₂ : Place K F₂) (hw : w₁.restrict F = w₂.restrict F)
    (T : Finset (Place K Z)) (hT : ∀ W, W ∈ T ↔ W.restrict F₁ = w₁ ∧ W.restrict F₂ = w₂)
    (T' : Finset (Place K Z')) (hT' : ∀ W, W ∈ T' ↔ W.restrict F₁ = w₁ ∧ W.restrict F₂ = w₂) :
    ∑ W ∈ T, W.ramificationIndex F₁ * W.inertiaDeg F₂
        + ∑ W ∈ T', W.ramificationIndex F₁ * W.inertiaDeg F₂
      = w₁.inertiaDeg F * w₂.ramificationIndex F := by
  classical
  have : CharZero F₂ := charZero_of_injective_algebraMap (algebraMap F F₂).injective
  have : Algebra.IsSeparable F F₁ := Algebra.IsSeparable.of_integral F F₁
  have : Algebra.IsSeparable F₂ Z := Algebra.IsSeparable.of_integral F₂ Z
  have : Algebra.IsSeparable F₂ Z' := Algebra.IsSeparable.of_integral F₂ Z'
  let base := (w₂.restrict F).fiberOver F₁
  let left := (w₂.fiberOver Z).image (fun z => z.restrict F₁)
  let right := (w₂.fiberOver Z').image (fun z => z.restrict F₁)
  let S := base ∪ (left ∪ right)
  obtain ⟨g, nz, values⟩ := exists_forall_ord_eq S (fun u => if u = w₁ then 1 else 0)
  have selected : w₁ ∈ base := (mem_fiberOver _).mpr hw
  have one : w₁.ord g = 1 := by
    rw [values w₁ (Finset.mem_union.mpr (Or.inl selected)), ite_eq_left rfl]
  have off (u : Place K F₁) (hu : u ∈ S) (ne : u ≠ w₁) : u.ord g = 0 := by
    rw [values u hu, ite_eq_right ne]
  have norm : (w₂.restrict F).ord (Algebra.norm F g) = w₁.inertiaDeg F := by
    rw [ord_norm_eq_sum_fiberOver_of_isSeparable (w₂.restrict F) nz,
      Finset.sum_eq_single_of_mem w₁ selected]
    · rw [one, mul_one]
    · intro u hu ne
      rw [off u (Finset.mem_union.mpr (Or.inl hu)) ne, mul_zero]
  have leftOrder := component_order w₁ w₂ T hT nz one (fun z hz =>
    off (z.restrict F₁) (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image_of_mem (fun u : Place K Z => u.restrict F₁) hz))))))
  have rightOrder := component_order w₁ w₂ T' hT' nz one (fun z hz =>
    off (z.restrict F₁) (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image_of_mem (fun u : Place K Z' => u.restrict F₁) hz))))))
  have factor := Algebra.algebraMap_norm_eq_norm_mul_norm_of_adjoin_eq_top hgen hgen' hdeg hne g
  have l := (map_ne_zero_iff _ (algebraMap F₁ Z).injective).mpr nz
  have r := (map_ne_zero_iff _ (algebraMap F₁ Z').injective).mpr nz
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, leftOrder, rightOrder,
    ← w₂.ord_mul (Algebra.norm_ne_zero_iff.mpr l) (Algebra.norm_ne_zero_iff.mpr r),
    ← factor, w₂.ord_restrict, norm, Nat.cast_mul, mul_comm]

end AlgebraicCurve.Place

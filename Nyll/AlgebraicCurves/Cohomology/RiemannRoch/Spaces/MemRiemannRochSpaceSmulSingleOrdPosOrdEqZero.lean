/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceOrdSubEqOneHasValueCurve
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder

/-! # Separating two places with a single allowed pole -/

public section

namespace AlgebraicCurve

theorem exists_mem_riemannRochSpace_smul_single_ord_pos_and_ord_eq_zero
    (k F : Type*) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurveOver k F]
      [Algebra.EssFiniteType k F]
    (c s s' : Place k F) (hsc : s ≠ c) (hs'c : s' ≠ c) (hss' : s ≠ s') :
    ∃ g : F, g ∈ riemannRochSpace (((2 * genusFF k F + 1 : ℕ) : ℤ) • Finsupp.single c (1 : ℤ)) ∧
      0 < s.ord g ∧ s'.ord g = 0 := by
  let E : Divisor k F := (((2 * genusFF k F + 1 : ℕ) : ℤ) • Finsupp.single c (1 : ℤ))
  let D : Divisor k F := E - Finsupp.single s 1
  have degree : 2 * (genusFF k F : ℤ) ≤ D.degree := by
    unfold D E
    rw [map_sub, map_zsmul, Divisor.degree_single, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed,
      smul_eq_mul]
    push_cast
    omega
  obtain ⟨g, sectionD, sharp⟩ := exists_section_of_large_degree D degree s'
  have bound : D ≤ E := sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
  refine ⟨g, lSpace_mono bound sectionD, ?_, ?_⟩
  · have nz : g ≠ 0 := by
      intro zero
      apply sharp
      rw [zero]
      exact (LSpace _).zero_mem
    have lower := (mem_lSpace_iff_ord.mp sectionD).resolve_left nz s
    unfold D E at lower
    rw [sub_apply, Finsupp.single_eq_same, smul_apply,
      Finsupp.single_eq_of_ne hsc, smul_zero] at lower
    omega
  · rw [ord_eq_neg_of_mem_lSpace_not_mem_sub_single s' sectionD sharp]
    unfold D E
    rw [sub_apply, Finsupp.single_eq_of_ne hss'.symm, smul_apply,
      Finsupp.single_eq_of_ne hs'c, smul_zero, sub_zero, neg_zero]

end AlgebraicCurve

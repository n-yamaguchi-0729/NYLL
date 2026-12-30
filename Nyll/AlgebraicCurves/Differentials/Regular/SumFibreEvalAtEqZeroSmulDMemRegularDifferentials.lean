/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.SumEqZeroHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.DvdOrdIsRegularDiffDlog
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Evaluation on a simple fibre via logarithmic differentials -/

public section

namespace AlgebraicCurve

open KaehlerDifferential

/-- At a simple zero of g, multiplying dlog g by a coefficient h gives
residue h(v) whenever h dg is regular at v. -/
theorem Place.hasSimpleResidue_smul_dlog_of_ord_one
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (v : Place K F)
    [v.DCoordGenerates] (rat : v.IsRational) {g h : F} (order : v.ord g = 1)
    (regular : v.IsRegularAt (h • D K F g)) :
    v.HasSimpleResidue (h • dlog K g) (v.evalAt h) := by
  have ng : g ≠ 0 := by
    intro eq
    rw [eq, v.ord_zero] at order
    exact zero_ne_one order
  let b := v.differentialCoeff (D K F g)
  have residue : v.localResidue (g⁻¹ * b) = 1 := by
    have val := v.localResidue_dlog g
    rw [order, Int.cast_one, dlog, v.differentialCoeff_smul] at val
    exact val
  have pole : v.ord (g⁻¹ * b) < 0 := by
    by_contra! integral
    exact one_ne_zero (residue.symm.trans
      (v.localResidue_of_mem (v.integral_iff_order.mpr integral)))
  have nz : b ≠ 0 := by
    intro eq
    rw [eq, mul_zero, v.ord_zero] at pole
    exact lt_irrefl _ pole
  rw [v.ord_mul (inv_ne_zero ng) nz, v.ord_inv, order] at pole
  have hb : b ∈ v.toValuationSubring :=
    v.differentialCoeff_D_mem_of_mem (v.integral_iff_order.mpr (by rw [order]; exact zero_le_one))
  have hh : h ∈ v.toValuationSubring := by
    by_cases hzero : h = 0
    · rw [hzero]
      exact zero_mem _
    obtain ⟨f, hf, eq⟩ := regular
    have mul : h * b = f :=
      (v.differentialCoeff_smul h (D K F g)).symm.trans (v.differentialCoeff_unique eq)
    have nonneg := v.ord_nonneg_of_mem hf
    rw [← mul, v.ord_mul hzero nz] at nonneg
    exact v.integral_iff_order.mpr (by omega)
  have unit : v.HasValue (v.uniformizer * (g⁻¹ * b)) 1 := by
    have mem : v.uniformizer * (g⁻¹ * b) ∈ v.toValuationSubring := by
      rw [← mul_assoc]
      refine mul_mem (v.integral_iff_order.mpr ?_) hb
      rw [v.ord_mul v.uniformizer_ne_zero (inv_ne_zero ng), v.ord_uniformizer, v.ord_inv, order]
      decide
    refine ⟨mem, ?_⟩
    rw [← v.localResidue_simplePole _ mem, residue, map_one]
  have eval : v.HasValue h (v.evalAt h) := ⟨hh, (v.algebraMap_evalAt rat hh).symm⟩
  refine ⟨h * (g⁻¹ * b), ?_, ?_⟩
  · rw [dlog, mul_smul, mul_smul, show b • v.dCoord = D K F g from
      v.differentialCoeff_smul_dCoord _]
  · rw [mul_left_comm]
    simpa only [mul_one] using eval.mul unit

theorem sum_fibre_evalAt_eq_zero_of_smul_D_mem_regularDifferentials
    (K F : Type*) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F]
    (f h : F) (hω : h • KaehlerDifferential.D K F f ∈ regularDifferentials K F)
    (t : K)
    (hsimple : ∀ v : Place K F,
      0 < v.ord (f - algebraMap K F t) → v.ord (f - algebraMap K F t) = 1)
    (Z : Finset (Place K F)) (hZ : ∀ v : Place K F, v ∈ Z ↔ 0 < v.ord (f - algebraMap K F t)) :
    ∑ v ∈ Z, v.evalAt h = 0 := by
  obtain ⟨_, _, finite⟩ := hfg
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  let g := f - algebraMap K F t
  have regular (v : Place K F) : v.IsRegularAt (h • D K F g) := by
    unfold g
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact mem_regularDifferentials_iff.mp hω v
  have values (v : Place K F) (hv : v ∈ Z) :
      v.HasSimpleResidue (h • dlog K g) (v.evalAt h) :=
    v.hasSimpleResidue_smul_dlog_of_ord_one
      (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v))
      (hsimple v ((hZ v).mp hv)) (regular v)
  refine sum_eq_zero_of_forall_hasSimpleResidue_of_mem_polarDifferentials Z
    (h • dlog K g) ?_ (fun v => v.evalAt h) values
  intro v
  refine ⟨fun outside => ?_, fun inside => (values v inside).hasSimplePoleAt⟩
  have le : v.ord g ≤ 0 := le_of_not_gt fun pos => outside ((hZ v).mpr pos)
  have integral : g⁻¹ ∈ v.toValuationSubring :=
    v.integral_iff_order.mpr (by rw [v.ord_inv]; exact neg_nonneg.mpr le)
  obtain ⟨a, ha, eq⟩ := regular v
  refine ⟨g⁻¹ * a, mul_mem integral ha, ?_⟩
  rw [dlog, mul_smul, ← eq, smul_comm]

end AlgebraicCurve

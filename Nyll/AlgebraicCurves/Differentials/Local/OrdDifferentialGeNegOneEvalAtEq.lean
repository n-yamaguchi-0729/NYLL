/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.LocalCoordinate
public import Nyll.AlgebraicCurves.Differentials.Residues.MemPolarDifferentialsHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Prescribing the simple residues of a degree-zero divisor -/

public section

namespace AlgebraicCurve

/-- Read the order and evaluation in the distinguished coordinate directly
from a simple residue. -/
theorem Place.HasSimpleResidue.order_and_eval
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Nontrivial Ω[F⁄K]]
    {v : Place K F} [v.DCoordGenerates] {η : Ω[F⁄K]} {a : K}
    (h : v.HasSimpleResidue η a) (hv : v.IsRational) :
    -1 ≤ v.ordDifferential η ∧ v.evalAt (v.dCoordFn * v.differentialCoeff η) = a := by
  obtain ⟨f, eq, val⟩ := h
  rw [Place.ordDifferential, v.differentialCoeff_unique eq, Place.dCoordFn]
  constructor
  · by_cases hf : f = 0
    · rw [hf, v.ord_zero]
      decide
    · have nonneg := v.ord_nonneg_of_mem val.mem
      rw [v.ord_mul v.uniformizer_ne_zero hf, v.ord_uniformizer] at nonneg
      omega
  · apply (algebraMap K v.ResidueField).injective
    exact (v.algebraMap_evalAt hv val.mem).trans val.residue_eq

theorem exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    (D : Divisor K F) (hD0 : Divisor.degree D = 0) :
    ∃ η : Ω[F⁄K], (∀ v : Place K F, -1 ≤ v.ordDifferential η) ∧
      ∀ v : Place K F, Place.evalAt v (v.dCoordFn * v.differentialCoeff η) = (D v : K) := by
  obtain ⟨x, _, finite⟩ := hfg
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have total : ∑ v ∈ D.support, (D v : K) = 0 := by
    rw [Divisor.degree_eq_sum] at hD0
    simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at hD0
    rw [← Int.cast_sum, hD0, Int.cast_zero]
  obtain ⟨η, polar, values⟩ := exists_mem_polarDifferentials_forall_hasSimpleResidue_of_sum_eq_zero
    D.support (fun v => (D v : K)) total
  have atPlace (v : Place K F) : v.HasSimpleResidue η (D v : K) := by
    by_cases hv : v ∈ D.support
    · exact values v hv
    · obtain ⟨f, hf, heq⟩ := (polar v).1 hv
      rw [Finsupp.notMem_support_iff.mp hv, Int.cast_zero, heq]
      exact Place.hasSimpleResidue_zero_of_mem hf
  have both := fun v : Place K F => (atPlace v).order_and_eval
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v))
  exact ⟨η, fun v => (both v).1, fun v => (both v).2⟩

end AlgebraicCurve

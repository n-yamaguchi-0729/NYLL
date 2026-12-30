/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremFunctionField

/-! # Summing prescribed residues over a perfect field -/

public section

namespace AlgebraicCurve

open AlgebraicCurves.Differentials.Residues.Proofs
open ResidueTheorem_functionField_of_smoothOfRelativeDimension_one.FFP
  (residueTheorem_of_isCurveOver)

/-- Over a perfect field the trace of a simple residue coming from the
constant field counts it with the degree of the place. -/
theorem sum_degree_smul_of_simple_residues
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    (S : Finset (Place K F)) (ω : Ω[F⁄K]) (polar : ω ∈ polarDifferentials K F S)
    (a : Place K F → K) (values : ∀ v ∈ S, v.HasSimpleResidue ω (a v)) :
    ∑ v ∈ S, v.deg • a v = 0 := by
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let r := fun v : Place K F => Algebra.trace K v.ResidueField
    (v.localResidue (v.differentialCoeff ω))
  have sum : ∑ᶠ v, r v = 0 := by
    by_cases zero : ω = 0
    · apply finsum_eq_zero_of_forall_eq_zero
      intro v
      simp only [r, zero, Place.differentialCoeff_zero, map_zero]
    · have vanish := residueTheorem_of_isCurveOver K F zero 1
      change ∑ᶠ v, kaehlerResidueTerm ω (diagonalHom K F 1) v = 0 at vanish
      simpa only [kaehlerResidueTerm, diagonalHom_apply, one_mul, r] using vanish
  have support : Function.support r ⊆ (S : Set (Place K F)) := by
    intro v hv
    by_contra outside
    obtain ⟨f, hf, eq⟩ := (polar v).1 outside
    apply hv
    unfold r
    rw [v.differentialCoeff_unique eq, v.localResidue_of_mem hf, map_zero]
  rw [finsum_eq_finsetSum_of_support_subset _ support] at sum
  refine Eq.trans (Finset.sum_congr rfl ?_) sum
  intro v hv
  obtain ⟨f, eq, value⟩ := values v hv
  unfold r
  rw [v.differentialCoeff_unique eq, v.localResidue_simplePole f value.mem, value.residue_eq,
    Algebra.trace_algebraMap, Place.deg]

theorem sum_eq_zero_of_forall_hasSimpleResidue_of_mem_polarDifferentials
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    (S : Finset (AlgebraicCurve.Place K F)) (ω : Ω[F⁄K])
    (hω : ω ∈ AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F)))
    (a : AlgebraicCurve.Place K F → K) (ha : ∀ v ∈ S, v.HasSimpleResidue ω (a v)) :
    ∑ v ∈ S, a v = 0 := by
  simpa only [IsCurveOver.deg_eq_one_of_isAlgClosed, one_smul] using
    sum_degree_smul_of_simple_residues S ω hω a ha

end AlgebraicCurve

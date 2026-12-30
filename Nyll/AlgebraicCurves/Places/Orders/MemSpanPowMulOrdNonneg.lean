/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.LSpaceNsmulSuccPoleDivisorLeSupMapMulLeft
public import Nyll.AlgebraicCurves.FunctionFields.EllNsmulEqAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZeroEllZeroEqOne

/-!
# Generating functions regular off the poles of a coordinate

The sum of all pole orders on the specified support bounds each one.
The Riemann–Roch recurrence then shows that any subspace stable under
multiplication by the coordinate and containing one sufficiently large
step contains the whole filtration.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Exists_forall_mem_span_pow_mul_of_forall_ord_nonneg
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord
  AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
  AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open AlgebraicCurve

noncomputable section

theorem fd_lSpace_nsmul_poleDivisor
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) :
    ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)) := by
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField hx inferInstance
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) :=
    (finiteDimensional_lSpace_zero_and_ell_zero_eq_one_of_isAlgClosed_of_transcendental
      K x hx inferInstance).1
  intro M
  exact finiteDimensional_lSpace _

theorem exists_mem_lSpace_nsmul_of_forall_ord_nonneg
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (h : F) (hh : ∀ v : Place K F, 0 ≤ v.ord x → 0 ≤ v.ord h) :
    ∃ M : ℕ, h ∈ LSpace (M • D) := by
  let weight (v : Place K F) := (-v.ord h).toNat
  let M := ∑ v ∈ D.support, weight v
  refine ⟨M, mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)⟩
  rw [smul_apply, nsmul_eq_mul, neg_le]
  have effective : 0 ≤ D v := (le_max_left _ _).trans_eq (hD v).symm
  rcases le_or_gt 0 (v.ord h) with regular | pole
  · exact (neg_nonpos.mpr regular).trans (mul_nonneg (Int.natCast_nonneg M) effective)
  have pos : 0 < D v := by
    rw [hD]
    exact (neg_pos.mpr (lt_of_not_ge fun hx => pole.not_ge (hh v hx))).trans_le (le_max_right _ _)
  have bound : weight v ≤ M :=
    Finset.single_le_sum (f := weight) (fun w _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr pos.ne')
  calc
    -v.ord h ≤ (weight v : ℤ) := Int.self_le_toNat _
    _ ≤ (M : ℤ) := Int.ofNat_le.mpr bound
    _ ≤ (M : ℤ) * D v := le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)

private theorem stable_filtration {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Divisor K F) (effective : ∀ v, 0 ≤ D v) (N : ℕ) (T : F →ₗ[K] F)
    (step : ∀ m : ℕ, N ≤ m → LSpace ((m + 1) • D) ≤ LSpace (m • D) ⊔ (LSpace (m • D)).map T)
    (U : Submodule K F) (initial : LSpace (N • D) ≤ U) (stable : U.map T ≤ U)
    (m : ℕ) : LSpace (m • D) ≤ U := by
  have early (j : ℕ) (bound : j ≤ N) : LSpace (j • D) ≤ U := by
    refine (lSpace_mono ?_).trans initial
    intro v
    rw [smul_apply, smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr bound) (effective v)
  induction m with
  | zero => exact early 0 (Nat.zero_le _)
  | succ m ih =>
    rcases lt_or_ge m N with small | large
    · exact early _ small
    · exact (step m large).trans (sup_le ih ((Submodule.map_mono ih).trans stable))

theorem _root_.AlgebraicCurve.exists_forall_mem_span_pow_mul_of_forall_ord_nonneg
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ∃ M₁ : ℕ, ∀ h : F, (∀ v : Place K F, 0 ≤ v.ord x → 0 ≤ v.ord h) →
      h ∈ Submodule.span K {g : F | ∃ j : ℕ, ∃ y ∈ LSpace (M₁ • D), g = x ^ j * y} := by
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField hx inferInstance
  obtain ⟨_, M, _, linear⟩ := exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental x hx D hD
  have effective (v : Place K F) : 0 ≤ D v := (le_max_left _ _).trans_eq (hD v).symm
  have degree := Divisor.degree_nonneg_of_nonneg (D := D) effective
  have step := lSpace_nsmul_succ_poleDivisor_le_sup_map_mulLeft_of_ell_eq x D hD
    (fd_lSpace_nsmul_poleDivisor x hx D) M D.degree.toNat (genusFF K F)
    (fun n hn => by rw [linear n hn, Int.toNat_of_nonneg degree])
  refine ⟨M + 1, fun h regular => ?_⟩
  obtain ⟨m, hm⟩ := exists_mem_lSpace_nsmul_of_forall_ord_nonneg x D hD h regular
  refine stable_filtration D effective (M + 1) (LinearMap.mulLeft K x) step _ ?_ ?_ m hm
  · exact fun y hy => Submodule.subset_span ⟨0, y, hy, by rw [pow_zero, one_mul]⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨j, y, hy, rfl⟩
    erw [Submodule.mem_comap]
    apply Submodule.subset_span
    exact ⟨j + 1, y, hy, by rw [LinearMap.mulLeft_apply, pow_succ', mul_assoc]⟩

end
end AlgebraicCurves.Places.Proofs.Exists_forall_mem_span_pow_mul_of_forall_ord_nonneg
end ProofImplementation

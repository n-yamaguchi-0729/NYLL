module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Cohomology.LogDeRham
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Differentials.IrreducibleDCoordEqDHasPoleOrderLEIff
public import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry

/-!
# Place has Pole Order LE one inv smul D and has Log Residue int Cast ord
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_hasPoleOrderLE_one_inv_smul_D_and_hasLogResidue_intCast_ord
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.hasPoleOrderLE_one_inv_smul_D_and_hasLogResidue_intCast_ord
    {K : Type*} [Field K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (f : F) (hf : f ≠ 0) (v : Place K F) :
    v.HasPoleOrderLE 1 (f⁻¹ • KaehlerDifferential.D K F f) ∧
      v.HasLogResidue (f⁻¹ • KaehlerDifferential.D K F f) ((v.ord f : ℤ) : K) := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  obtain ⟨x, _, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  let g := Place.diffCoeff v.uniformizer (KaehlerDifferential.D K F f)
  have expansion : g • v.dCoord = KaehlerDifferential.D K F f :=
    Place.diffCoeff_smul_D (t := v.uniformizer) (v.exists_eq_smul_dCoord _)
  have value := Place.mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord
    (K := K) x v v.ord_uniformizer hf
  have rat := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have residue : v.HasLogResidue (f⁻¹ • KaehlerDifferential.D K F f) (v.ord f : K) := by
    refine ⟨g / f, ?_, ?_⟩
    · rw [div_eq_inv_mul, mul_smul, expansion]
    · change v.HasValue (v.uniformizer * (g / f)) (v.ord f : K)
      rw [← mul_div_assoc]
      exact ⟨value.1, (v.algebraMap_evalAt rat value.1).symm.trans
        (congrArg (algebraMap K v.ResidueField) value.2)⟩
  exact ⟨residue.hasPoleOrderLE, residue⟩

end AlgebraicCurves.Places.Proofs.Place_hasPoleOrderLE_one_inv_smul_D_and_hasLogResidue_intCast_ord
end ProofImplementation

attribute [-simp] AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

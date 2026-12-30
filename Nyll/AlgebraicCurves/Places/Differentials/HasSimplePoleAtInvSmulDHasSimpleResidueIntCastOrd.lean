module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Places.Differentials.HasPoleOrderLEOneInvSmulDHasLogResidueIntCastOrd

/-!
# Place has Simple Pole At inv smul D and has Simple Residue int Cast ord
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_hasSimplePoleAt_inv_smul_D_and_hasSimpleResidue_intCast_ord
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
attribute [-simp] AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

open _root_.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place
end AlgebraicCurve.Place
open scoped _root_.AlgebraicCurve _root_.AlgebraicCurve.Place in
theorem AlgebraicCurve.Place.isRegularAt_of_hasSimpleResidue_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {ω : Ω[F⁄K]}
    (h : v.HasSimpleResidue ω 0) : v.IsRegularAt ω := by
  obtain ⟨f, eq, value⟩ := h
  refine ⟨f, v.mem_toValuationSubring_of_ord_nonneg ?_, eq⟩
  by_cases hf : f = 0
  · rw [hf, v.ord_zero]
  have nz : v.uniformizer ≠ 0 := by
    intro hzero
    have one := v.ord_uniformizer
    rw [hzero, v.ord_zero] at one
    exact zero_ne_one one
  have vanish := (v.hasValue_iff_vanishesAt_sub _ _).mp value
  rw [map_zero, sub_zero, v.vanishesAt_iff] at vanish
  have pos := vanish.resolve_left (mul_ne_zero nz hf)
  rw [v.ord_mul nz hf, v.ord_uniformizer] at pos
  omega

theorem _root_.AlgebraicCurve.Place.hasSimplePoleAt_inv_smul_D_and_hasSimpleResidue_intCast_ord
    {K : Type*} [Field K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (f : F) (hf : f ≠ 0) (v : Place K F) :
    v.HasSimplePoleAt (f⁻¹ • KaehlerDifferential.D K F f) ∧
      v.HasSimpleResidue (f⁻¹ • KaehlerDifferential.D K F f) ((v.ord f : ℤ) : K) := by
  have residue : v.HasSimpleResidue (f⁻¹ • KaehlerDifferential.D K F f) (v.ord f : K) :=
    (Place.hasPoleOrderLE_one_inv_smul_D_and_hasLogResidue_intCast_ord f hf v).2
  exact ⟨residue.hasSimplePoleAt, residue⟩

end AlgebraicCurves.Places.Proofs.Place_hasSimplePoleAt_inv_smul_D_and_hasSimpleResidue_intCast_ord
end ProofImplementation

attribute [-simp] AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

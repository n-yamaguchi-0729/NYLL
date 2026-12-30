/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.BivariateGaussMinpoly
public import Nyll.AlgebraicCurves.Places.Evaluation.BivariateEvaluation
public import Mathlib.Algebra.CharZero.Infinite
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsTranscendental
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational

/-! # Nonvanishing of the leading coefficient on a regular fibre

Reduce the integral minimal polynomial in the restricted valuation ring.
A zero leading coefficient would then give a common root of every coefficient,
contradicting primitivity.
-/

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate

namespace AlgebraicCurves.Places.Proofs
namespace Place_eval_leadingCoeff_ne_zero_of_forall_mem_toValuationSubring.AlgebraicCurve.Place

theorem rf_gauss_minpoly {K F : Type*} [Field K] [Field F] [Algebra K F]
    {z : F} (hz : Transcendental K z) (y : F)
    [FiniteDimensional (IntermediateField.adjoin K ({z} : Set F)) F]
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (c : IntermediateField.adjoin K ({z} : Set F)) :
    ((G.map (Polynomial.mapRingHom (algebraMap K (IntermediateField.adjoin K ({z} : Set F))))).map
        (evalRingHom (⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ :
          IntermediateField.adjoin K ({z} : Set F)))).eval c
      = ((G.leadingCoeff).map (algebraMap K (IntermediateField.adjoin K ({z} : Set F)))).eval
            ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
        * (minpoly (IntermediateField.adjoin K ({z} : Set F)) y).eval c :=
  by
    rw [map_evalRingHom_eq_C_mul_minpoly_of_transcendental hz y G hGirr hG, eval_mul, eval_C]

end Place_eval_leadingCoeff_ne_zero_of_forall_mem_toValuationSubring.AlgebraicCurve.Place
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place

private theorem eval_on_extension {K L F : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F] [Algebra.IsIntegral L F]
    {v : Place K L} (hv : v.IsRational) {a : L} (ha : a ∈ v.toValuationSubring)
    (w : Place K F) (hw : w.restrict L = v) :
    w.evalAt (algebraMap L F a) = v.evalAt a :=
  evalAt_map_eq_of_comap_eq (RingHom.id K) (algebraMap L F)
    (fun c => (IsScalarTower.algebraMap_apply K L F c).symm) v w
    (congrArg Place.toValuationSubring hw) hv ha

private theorem some_coefficient_nonzero {K : Type*} [Field K] {G : K[X][Y]}
    (h : G.IsPrimitive) (c : K) : ∃ n, (G.coeff n).eval c ≠ 0 := by
  by_contra! roots
  have hd : C (X - C c) ∣ G :=
    (C_dvd_iff_dvd_coeff _ _).mpr fun n => dvd_iff_isRoot.mpr (roots n)
  have hu := isPrimitive_iff_isUnit_of_C_dvd.mp h _ hd
  exact one_ne_zero ((natDegree_X_sub_C c).symm.trans (natDegree_eq_zero_of_isUnit hu))

theorem eval_leadingCoeff_ne_zero_of_forall_mem_toValuationSubring
    {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F]
    (x₀ : F) [FiniteDimensional (IntermediateField.adjoin K ({x₀} : Set F)) F]
    (hrat : ∀ w : Place K F, w.IsRational)
    {z y : F} (hz : Transcendental K z)
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (z₀ : K) (Q : Place K F) (hzQ : z ∈ Q.toValuationSubring) (hQ : Q.evalAt z = z₀)
    (hreg : ∀ w : Place K F, z ∈ w.toValuationSubring → w.evalAt z = z₀ → y ∈ w.toValuationSubring)
      :
    G.leadingCoeff.eval z₀ ≠ 0 := by
  let L := IntermediateField.adjoin K ({z} : Set F)
  let a : L := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have finite : FiniteDimensional L F := finiteDimensional_adjoin_of_transcendental x₀ hz
  have char : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have sep : Algebra.IsSeparable L F := Algebra.IsSeparable.of_integral _ _
  let v := Q.restrict L
  have hv : v.IsRational := Q.isRational_restrict (hrat Q)
  have ha : a ∈ v.toValuationSubring := (Q.mem_restrict_iff (f := a)).mpr hzQ
  have value : v.evalAt a = z₀ :=
    (eval_on_extension hv ha Q rfl).symm.trans hQ
  have integral : IsIntegral v.toValuationSubring y := by
    have regular (w : Place K F) (hw : w.restrict L = v) : y ∈ w.toValuationSubring := by
      apply hreg w
      · apply (w.mem_restrict_iff (f := a)).mp
        rwa [hw]
      · exact (eval_on_extension hv ha w hw).trans value
    obtain ⟨b, hb⟩ := v.exists_integralClosureAt_of_forall_mem regular
    rw [← hb]
    exact b.property
  have primitive : G.IsPrimitive := by
    apply hGirr.isPrimitive
    intro degree
    have constant := eq_C_of_natDegree_eq_zero degree
    rw [constant, Polynomial.map_C, evalEval_C, coe_mapRingHom, eval_map, ← aeval_def] at hG
    have zero : G.coeff 0 = 0 := by
      apply transcendental_iff_injective.mp hz
      exact hG.trans (map_zero (aeval z)).symm
    exact hGirr.ne_zero (constant.trans (by rw [zero, map_zero]))
  obtain ⟨n, hn⟩ := some_coefficient_nonzero primitive z₀
  let b := (minpoly v.toValuationSubring y).coeff n
  have coeff := congrArg (fun H : L[X] => H.coeff n)
    (map_evalRingHom_eq_C_mul_minpoly_of_transcendental hz y G hGirr hG)
  change ((G.map (mapRingHom (algebraMap K L))).map (evalRingHom a)).coeff n =
    (C ((G.leadingCoeff.map (algebraMap K L)).eval a) * minpoly L y).coeff n at coeff
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (K := L) integral] at coeff
  simp only [coeff_map, coe_evalRingHom, coe_mapRingHom, coeff_C_mul] at coeff
  intro vanishes
  apply hn
  erw [← value, ← v.evalAt_eval hv _ ha, coeff,
    v.evalAt_mul hv (v.eval_mem G.leadingCoeff ha) b.property, v.evalAt_eval hv _ ha,
    value, vanishes, zero_mul]

end AlgebraicCurve.Place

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
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

/-!
# Degree of a divisor with weights at zero, 1728 and infinity

Clearing denominators gives a divisor identity. Two principal divisors
account for the finite fibres and only the pole divisor contributes to the degree.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Six_mul_degree_eq_mul_finrank_of_forall_eq_weightFloor_of_ord_eq_three_two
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
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open AlgebraicCurve

namespace DegC2

section Ord

variable {K : Type*} {FF : Type*} [Field K] [Field FF] [Algebra K FF] (w : Place K FF)

theorem ord_sub_algebraMap_eq_zero_of_ord_pos {t : FF} (ht : t ≠ 0) {c : K} (hc : c ≠ 0) (h : 0 <
  w.ord t) :
    w.ord (t - algebraMap K FF c) = 0 := by
  have nz := (map_ne_zero_iff _ (algebraMap K FF).injective).mpr (neg_ne_zero.mpr hc)
  rw [sub_eq_add_neg, ← map_neg, add_comm]
  exact (w.ord_add_eq_of_lt nz ht (by rw [w.ord_algebraMap]; exact h)).trans
    (w.ord_algebraMap (-c))

theorem ord_sub_algebraMap_eq_of_ord_neg {t : FF} (ht : t ≠ 0) (c : K) (h : w.ord t < 0) :
    w.ord (t - algebraMap K FF c) = w.ord t := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, sub_zero]
  rw [sub_eq_add_neg, ← map_neg]
  exact w.ord_add_eq_of_lt ht
    ((map_ne_zero_iff _ (algebraMap K FF).injective).mpr (neg_ne_zero.mpr hc))
    (by rw [w.ord_algebraMap]; exact h)

theorem ord_eq_zero_of_ord_sub_algebraMap_pos {t : FF} {c : K} (hc : c ≠ 0) (htc : t - algebraMap K
  FF c ≠ 0)
    (h : 0 < w.ord (t - algebraMap K FF c)) : w.ord t = 0 := by
  have nz := (map_ne_zero_iff _ (algebraMap K FF).injective).mpr hc
  have e := w.ord_add_eq_of_lt nz htc (by rw [w.ord_algebraMap]; exact h)
  rw [add_comm, sub_add_cancel, w.ord_algebraMap] at e
  exact e

end Ord

theorem ord_eq_of_ord_sub_algebraMap_neg {K : Type*} {FF : Type*} [Field K] [Field FF] [Algebra K
  FF] (w : Place K FF)
    {t : FF} (c : K) (htc : t - algebraMap K FF c ≠ 0) (h : w.ord (t - algebraMap K FF c) < 0) :
    w.ord t = w.ord (t - algebraMap K FF c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, sub_zero]
  have nz := (map_ne_zero_iff _ (algebraMap K FF).injective).mpr hc
  have e := w.ord_add_eq_of_lt htc nz (by rw [w.ord_algebraMap]; exact h)
  rw [sub_add_cancel] at e
  exact e

private theorem clear_weights (a b m : ℤ) (ha : 0 < a → a = 3) (hb : 0 < b → b = 2)
    (pole : a < 0 → b = a) (back : b < 0 → a = b) :
    6 * ((if 0 < a then 2 * m * a / 3 else 0) +
      (if 0 < b then m * b / 2 else 0) + (if a < 0 then m * a else 0)) =
      m * (4 * a + 3 * b + max 0 (-a)) := by
  by_cases neg : a < 0
  · simp only [pole neg, ite_eq_right (not_lt_of_ge neg.le), ite_eq_left neg,
      max_eq_right (neg_nonneg.mpr neg.le)]
    ring
  have regular : 0 ≤ b := le_of_not_gt fun h => neg ((back h).trans_lt h)
  rw [ite_eq_right neg, max_eq_left (neg_nonpos.mpr (le_of_not_gt neg))]
  have left : a = 0 ∨ a = 3 := (le_of_not_gt neg).eq_or_lt.imp Eq.symm ha
  have right : b = 0 ∨ b = 2 := regular.eq_or_lt.imp Eq.symm hb
  rcases left with rfl | rfl <;> rcases right with rfl | rfl <;> norm_num <;> omega

end DegC2

open DegC2 in
theorem
  _root_.AlgebraicCurve.six_mul_degree_eq_mul_finrank_of_forall_eq_weightFloor_of_ord_eq_three_two
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (y : F) (hy : Transcendental k y)
    (hfin : FiniteDimensional ↥(IntermediateField.adjoin k ({y} : Set F)) F)
    (h0 : ∀ w : AlgebraicCurve.Place k F, 0 < w.ord y → w.ord y = 3)
    (h1728 : ∀ w : AlgebraicCurve.Place k F, 0 < w.ord (y - 1728) → w.ord (y - 1728) = 2)
    (m : ℕ) (D : AlgebraicCurve.Divisor k F)
    (hD : ∀ w : AlgebraicCurve.Place k F,
      D w = (if 0 < w.ord y then (2 * (m : ℤ) * w.ord y) / 3 else 0)
          + (if 0 < w.ord (y - 1728) then ((m : ℤ) * w.ord (y - 1728)) / 2 else 0)
          + (if w.ord y < 0 then (m : ℤ) * w.ord y else 0)) :
    6 * D.degree = (m : ℤ) *
      (Module.finrank ↥(IntermediateField.adjoin k ({y} : Set F)) F : ℤ) := by
  have : FiniteDimensional ↥(IntermediateField.adjoin k ({y} : Set F)) F := hfin
  have : IsCurveOver k F := isCurveOver_of_transcendental_of_perfectField hy hfin
  have ny : y ≠ 0 := fun h => hy (by rw [h]; exact isAlgebraic_zero)
  have nt : y - 1728 ≠ 0 := by
    intro h
    apply hy
    rw [sub_eq_zero.mp h, ← map_ofNat (algebraMap k F) 1728]
    exact isAlgebraic_algebraMap (1728 : k)
  obtain ⟨A, hA, degA⟩ := HasPrincipalDivisors.exists_divisor (K := k) y ny
  obtain ⟨B, hB, degB⟩ := HasPrincipalDivisors.exists_divisor (K := k) (y - 1728) nt
  let P : Divisor k F := Finsupp.mapRange (fun z : ℤ => max 0 (-z))
    (by rw [neg_zero, max_self]) A
  have poles (v : Place k F) : P v = max 0 (-v.ord y) := by
    simp only [P, Finsupp.mapRange_apply, hA]
  have relation : (6 : ℤ) • D = (m : ℤ) • ((4 : ℤ) • A + (3 : ℤ) • B + P) := by
    apply Finsupp.ext
    intro v
    simp only [smul_apply, add_apply, smul_eq_mul, hA, hB, poles, hD]
    refine clear_weights _ _ _ (h0 v) (h1728 v) ?_ ?_
    · intro h
      simpa only [map_ofNat] using ord_sub_algebraMap_eq_of_ord_neg v ny (1728 : k) h
    · intro h
      rw [← map_ofNat (algebraMap k F) 1728] at nt h ⊢
      exact ord_eq_of_ord_sub_algebraMap_neg v 1728 nt h
  have degP := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental y hy P poles
  have result := congrArg Divisor.degree relation
  simpa only [map_zsmul, map_add, degA, degB, degP, smul_eq_mul, mul_zero, zero_add] using result

end Six_mul_degree_eq_mul_finrank_of_forall_eq_weightFloor_of_ord_eq_three_two
end AlgebraicCurves.Places.Proofs
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.IsCurveOver.instNontrivialKaehler
  AlgebraicCurve.IsCurveOver.instFreeKaehler
  AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors
  AlgebraicCurve.IsCurveOver.instFiniteResidue
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.mulAdele_apply
  AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one
  AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe
  AlgebraicCurve.mulAdele_one AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

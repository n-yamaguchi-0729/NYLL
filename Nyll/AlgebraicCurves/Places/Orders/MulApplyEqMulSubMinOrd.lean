/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.Places.Orders.FinsetSumNegOrdEqFinrank

import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
import Nyll.AlgebraicCurves.Divisors.Degree.PoleDivisorTranscendental
import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin

/-! # Vanishing of the remainder divisor

Coefficientwise Euclidean division defines an effective remainder.
Its degree is zero by the prescribed degree equality and the degree
of the pole divisor.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Mul_apply_eq_mul_sub_min_ord_of_eq_floor_of_mul_degree_eq_finrank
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

open AlgebraicCurve
open scoped IntermediateField

namespace E97cFloorExact

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem degree_eq_sum_support (hdeg1 : ∀ v : Place k F, v.deg = 1) (D : Divisor k F) :
    D.degree = ∑ v ∈ D.support, D v := by
  simpa only [hdeg1, Nat.cast_one, mul_one] using Divisor.degree_eq_sum D

theorem main
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F)
    (f : F) (hf : f ≠ 0)
    (m d : ℕ) (hd : 0 < d) (E : Divisor k F)
    (hE : ∀ v : Place k F, E v = ((m : ℤ) * (v.ord f - min 0 (v.ord x))) / (d : ℤ))
    (hdeg : (d : ℤ) * E.degree = (m : ℤ) * (Module.finrank (IntermediateField.adjoin k ({x} : Set
      F)) F : ℤ)) :
    ∀ v : Place k F, (d : ℤ) * E v = (m : ℤ) * (v.ord f - min 0 (v.ord x)) := by
  classical
  have : IsCurveOver k F := isCurveOver_of_transcendental_of_perfectField hx hfin
  obtain ⟨P, poles⟩ := exists_poleDivisor_of_transcendental x hx
  obtain ⟨B, orders, principal⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  let R : Divisor k F := m • (B + P) - d • E
  have value (v : Place k F) :
      R v = m * (v.ord f - min 0 (v.ord x)) - d * E v := by
    have pole : P v = -min 0 (v.ord x) := by rw [poles]; omega
    simp only [R, sub_apply, smul_apply, nsmul_eq_mul, add_apply,
      orders, pole]
    rw [← sub_eq_add_neg]
  have nonneg (v : Place k F) : 0 ≤ R v := by
    rw [value, hE, sub_nonneg, mul_comm (d : ℤ)]
    exact Int.ediv_mul_le _ (Int.ofNat_ne_zero.mpr hd.ne')
  have total : ∑ v ∈ R.support, R v = 0 := by
    rw [← degree_eq_sum_support (k := k) (F := F) IsCurveOver.deg_eq_one_of_isAlgClosed]
    unfold R
    rw [map_sub, map_nsmul, map_nsmul, map_add, principal, zero_add,
      degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental x hx P poles,
      nsmul_eq_mul, nsmul_eq_mul, hdeg, sub_self]
  intro v
  have zero : R v = 0 := by
    by_contra nz
    exact nz ((Finset.sum_eq_zero_iff_of_nonneg (fun Q _ => nonneg Q)).mp total v
      (Finsupp.mem_support_iff.mpr nz))
  exact (sub_eq_zero.mp ((value v).symm.trans zero)).symm

end E97cFloorExact

theorem _root_.AlgebraicCurve.mul_apply_eq_mul_sub_min_ord_of_eq_floor_of_mul_degree_eq_finrank
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F)
    (f : F) (hf : f ≠ 0)
    (m d : ℕ) (hd : 0 < d) (E : Divisor k F)
    (hE : ∀ v : Place k F, E v = ((m : ℤ) * (v.ord f - min 0 (v.ord x))) / (d : ℤ))
    (hdeg : (d : ℤ) * E.degree = (m : ℤ) * (Module.finrank (IntermediateField.adjoin k ({x} : Set
      F)) F : ℤ)) :
    ∀ v : Place k F, (d : ℤ) * E v = (m : ℤ) * (v.ord f - min 0 (v.ord x)) :=
  E97cFloorExact.main k x hx hfin f hf m d hd E hE hdeg
end AlgebraicCurves.Places.Proofs.Mul_apply_eq_mul_sub_min_ord_of_eq_floor_of_mul_degree_eq_finrank
end ProofImplementation

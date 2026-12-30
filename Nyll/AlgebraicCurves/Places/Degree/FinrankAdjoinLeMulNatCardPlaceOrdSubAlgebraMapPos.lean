/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Mathlib.Data.Set.Card
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Orders.FinsetSumOrdSubAlgebraMapEqFinrank
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Bounding the degree of a coordinate by the size of a fibre
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Finrank_adjoin_le_mul_natCard_place_ord_sub_algebraMap_pos_of_forall_ord_le
open _root_.AlgebraicCurve.Place in
attribute [-instance]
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
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe
  AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply
  AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open AlgebraicCurve

/-- The difference between the uniform bound and the degree counts the
unused multiplicity at each point of the fibre. -/
private theorem multiplicity_deficit {α : Type*} (w : α → ℤ) (S : Finset α)
    (hS : ∀ x, x ∈ S ↔ 0 < w x) (e : ℕ) :
    (↑(e * Nat.card {x : α // 0 < w x}) : ℤ) - ∑ x ∈ S, w x =
      ∑ x ∈ S, ((e : ℤ) - w x) := by
  have carrier : {x : α | 0 < w x} = (S : Set α) := Set.ext fun x => (hS x).symm
  have size : Nat.card {x : α // 0 < w x} = S.card := by
    change {x : α | 0 < w x}.ncard = S.card
    rw [carrier, Set.ncard_coe_finset]
  rw [size, Nat.cast_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem
  _root_.AlgebraicCurve.finrank_adjoin_le_mul_natCard_place_ord_sub_algebraMap_pos_of_forall_ord_le
    (K : Type*) [Field K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    (hfin : FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F) (a : K) (e : ℕ)
    (he : ∀ v : AlgebraicCurve.Place K F, 0 < v.ord (x - algebraMap K F a) → v.ord (x - algebraMap
      K F a) ≤ e) :
    Module.finrank ↥(IntermediateField.adjoin K ({x} : Set F)) F ≤
      e * Nat.card {v : AlgebraicCurve.Place K F // 0 < v.ord (x - algebraMap K F a)} := by
  obtain ⟨points, support, degree⟩ :=
    exists_finset_sum_ord_sub_algebraMap_eq_finrank_of_isAlgClosed K x hx hfin a
  have balance := multiplicity_deficit
    (fun v : Place K F => v.ord (x - algebraMap K F a)) points support e
  rw [degree] at balance
  have unused : 0 ≤ ∑ v ∈ points, ((e : ℤ) - v.ord (x - algebraMap K F a)) :=
    Finset.sum_nonneg fun v hv => sub_nonneg.mpr (he v ((support v).mp hv))
  have bound := sub_nonneg.mp (unused.trans_eq balance.symm)
  exact_mod_cast bound
end Finrank_adjoin_le_mul_natCard_place_ord_sub_algebraMap_pos_of_forall_ord_le
end AlgebraicCurves.Places.Proofs
end ProofImplementation

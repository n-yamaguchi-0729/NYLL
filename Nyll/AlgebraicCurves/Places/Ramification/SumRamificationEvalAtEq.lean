/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Places.Ramification.FinsumRamificationIndexSubOneEq

public import Nyll.AlgebraicCurves.Places.Ramification.SumFiberOrdEqFinrank
import Nyll.AlgebraicCurves.Places.Restriction.OrdRestrictAlongEqNatCardAlgHom
import Nyll.AlgebraicCurves.Places.Ramification.TamePlaceStabilizer
import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues

/-! # Grouping ramification contributions by values of a complex function -/

open AlgebraicCurves.Places.Proofs.Place_sum_fiber_ord_eq_finrank
open AlgebraicCurves.Places.Proofs
open Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.ProofAuxKcA.HilbertB

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_sum_ramification_evalAt_eq
open _root_.IsDedekindDomain.HeightOneSpectrum in
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK
  AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar
  kw_ffgc_finiteDimensional_adicCompletion
  kw_ffgc_isScalarTower_integersIntegersCompletion
  ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers
  kw_ffgc_continuousSMul_adicCompletionComap
  kw_ffgc_isScalarTower_integersCompletionCompletion
  instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal
  AlgebraicCurve.instHasCanonicalLocalResidueK
  AlgebraicCurve.instHasLocalResidue
  AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver
  AlgebraicCurve.HasSeparableResidue.of_perfectField
  instIsLocalHom_restrictSubringHom
  AlgebraicCurve.instHasCanonicalLocalResidueKStar
  ModularCurve.KwNo6Pin.isLocalRing_completion
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
  AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.mulAdele_apply
  AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one
  AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe
  AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
  AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
  AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

noncomputable section

namespace RamificationByValue
open AlgebraicCurve Polynomial

variable {F : Type*} [Field F] [Algebra ℂ F]
variable (x : F)

open IntermediateField
open FibreOrderCount (fib poles eFin eInf deg)

private theorem index_at_zero (tr : Transcendental ℂ x)
    [FiniteDimensional (adjoin ℂ {x}) F] (w : Place ℂ F) (b : ℂ)
    (zero : 0 < w.ord (x - algebraMap ℂ F b)) :
    w.ramificationIndexAlong (adjoin ℂ {x}).val = eFin x w b := by
  have one := (restrict_eq_basePlace x tr w b zero).2
  have scale := w.ord_restrict (F := adjoin ℂ {x})
    (AdjoinSimple.gen ℂ x - algebraMap ℂ (adjoin ℂ {x}) b)
  rw [one, mul_one, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply] at scale
  rw [Place.ramificationIndexAlong_eq_of_toRingHom_eq_algebraMap (adjoin ℂ {x}).val rfl]
  simpa only [FibreOrderCount.eFin, Int.toNat_natCast] using (congrArg Int.toNat scale).symm

private theorem index_at_pole (tr : Transcendental ℂ x)
    [FiniteDimensional (adjoin ℂ {x}) F] (w : Place ℂ F) (pole : w ∈ poles x) :
    w.ramificationIndexAlong (adjoin ℂ {x}).val = eInf x w := by
  have same : adjoin ℂ {x} = adjoin ℂ {x⁻¹} := by
    apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self ℂ x⁻¹)
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self ℂ x))
  have : FiniteDimensional (adjoin ℂ {x⁻¹}) F := by rw [← same]; infer_instance
  have pos : 0 < w.ord (x⁻¹ - algebraMap ℂ F 0) := by
    rw [map_zero, sub_zero, w.ord_inv, neg_pos]
    exact lt_of_not_ge fun h => pole (w.integral_iff_order.mpr h)
  have equal := index_at_zero x⁻¹ (fun h => tr (IsAlgebraic.inv_iff.mp h)) w 0 pos
  rw [same]
  simpa only [FibreOrderCount.eFin, FibreOrderCount.eInf, map_zero, sub_zero] using equal

variable [IsCurveOver ℂ F]

private theorem index_at_value (tr : Transcendental ℂ x)
    [FiniteDimensional (adjoin ℂ {x}) F] (w : Place ℂ F) (b : ℂ) (hw : w ∈ fib x b) :
    w.ramificationIndexAlong (adjoin ℂ {x}).val = eFin x w b := by
  apply index_at_zero x tr
  have rat := w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w)
  exact (w.mem_and_evalAt_eq_iff_ord_sub_algebraMap_pos rat x b
    (sub_ne_zero.mp (FibreOrderCount.sub_ne_zero x tr b))).mp hw

section RiemannHurwitz

variable [HasCanonicalDivisor (K := ℂ) (F := F)]

theorem rh_count (htr : Transcendental ℂ x)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F] (B : Finset ℂ)
    (hB : ∀ b w, w ∈ fib x b → eFin x w b ≠ 1 → b ∈ B)
    (t : ℂ → Finset (Place ℂ F)) (ht : ∀ b ∈ B, ∀ w, w ∈ t b ↔ w ∈ fib x b)
    (p : Finset (Place ℂ F)) (hp : ∀ w, w ∈ p ↔ w ∈ poles x) :
    (∑ b ∈ B, ∑ w ∈ t b, ((eFin x w b : ℤ) - 1)) + ∑ w ∈ p, ((eInf x w : ℤ) - 1)
      = 2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2 + 2 * (deg x : ℤ) := by
  classical
  have : Algebra.EssFiniteType ℂ F :=
    essFiniteType_of_finiteDimensional_adjoin_simple (x := x) inferInstance
  let defect (w : Place ℂ F) := (w.ramificationIndexAlong (adjoin ℂ {x}).val : ℤ) - 1
  let S := B.biUnion t ∪ p
  let regular := fun w : Place ℂ F => x ∈ w.toValuationSubring
  let value := fun w : Place ℂ F => w.evalAt x
  have supported : Function.support defect ⊆ (S : Set (Place ℂ F)) := by
    intro w nonzero
    by_cases reg : regular w
    · have hw : w ∈ fib x (value w) := ⟨reg, rfl⟩
      have branch : value w ∈ B := by
        apply hB _ _ hw
        intro simple
        apply nonzero
        unfold defect
        rw [index_at_value x htr w _ hw, simple, Nat.cast_one, sub_self]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨value w, branch, (ht _ branch w).mpr hw⟩)
    · exact Finset.mem_union_right _ ((hp w).mpr reg)
  have maps : ∀ w ∈ S.filter regular, value w ∈ B := by
    intro w hw
    obtain ⟨hS, reg⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_union.mp hS with fin | inf
    · obtain ⟨b, hb, member⟩ := Finset.mem_biUnion.mp fin
      change w.evalAt x ∈ B
      rw [((ht b hb w).mp member).2]
      exact hb
    · exact False.elim (((hp w).mp inf) reg)
  have finite (b : ℂ) (hb : b ∈ B) :
      (S.filter regular).filter (fun w => value w = b) = t b := by
    ext w
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h => (ht b hb w).mpr ⟨h.1.2, h.2⟩, fun h => ?_⟩
    have hw := (ht b hb w).mp h
    exact ⟨⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hb, h⟩), hw.1⟩, hw.2⟩
  have infinity : S.filter (fun w => ¬regular w) = p := by
    ext w
    rw [Finset.mem_filter]
    exact ⟨fun h => (hp w).mpr h.2, fun h => ⟨Finset.mem_union_right _ h, (hp w).mp h⟩⟩
  have count : ∑ w ∈ S, defect w =
      2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2 + 2 * (deg x : ℤ) :=
    (finsum_eq_sum_of_support_subset defect supported).symm.trans
      (finsum_ramificationIndexAlong_sub_one_eq htr)
  rw [← count, ← Finset.sum_filter_add_sum_filter_not S regular defect,
    ← Finset.sum_fiberwise_of_maps_to maps, infinity]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [finite b hb]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold defect
    rw [index_at_value x htr w b ((ht b hb w).mp hw)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    unfold defect
    rw [index_at_pole x htr w ((hp w).mp hw)]

end RiemannHurwitz

end RamificationByValue

end

section MainStatement

open AlgebraicCurve IntermediateField

namespace RiemannHurwitzByValue

theorem sum_ramification_evalAt_eq {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    [HasCanonicalDivisor (K := ℂ) (F := F)]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F]
    (B : Finset ℂ)
    (hB : ∀ (b : ℂ) (w : Place ℂ F), x ∈ w.toValuationSubring → Place.evalAt w x = b →
      (w.ord (x - algebraMap ℂ F b)).toNat ≠ 1 → b ∈ B)
    (t : ℂ → Finset (Place ℂ F))
    (ht : ∀ b ∈ B, ∀ w : Place ℂ F, w ∈ t b ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b)
    (p : Finset (Place ℂ F)) (hp : ∀ w : Place ℂ F, w ∈ p ↔ x ∉ w.toValuationSubring) :
    (∑ b ∈ B, ∑ w ∈ t b, (((w.ord (x - algebraMap ℂ F b)).toNat : ℤ) - 1)) +
        ∑ w ∈ p, (((w.ord x⁻¹).toNat : ℤ) - 1) =
      2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2 +
        2 * (Module.finrank (↥(adjoin ℂ ({x} : Set F))) F : ℤ) := by
  refine RamificationByValue.rh_count x htr B ?_ t ht p hp
  exact fun b w hw => hB b w hw.1 hw.2

end RiemannHurwitzByValue

end MainStatement

open AlgebraicCurve IntermediateField

theorem _root_.AlgebraicCurve.Place.sum_ramification_evalAt_eq {F : Type*} [Field F] [Algebra ℂ F]
  [IsCurveOver ℂ F]
    [HasCanonicalDivisor (K := ℂ) (F := F)]
    {x : F} (htr : Transcendental ℂ x) [FiniteDimensional (↥(adjoin ℂ ({x} : Set F))) F]
    (B : Finset ℂ)
    (hB : ∀ (b : ℂ) (w : Place ℂ F), x ∈ w.toValuationSubring → Place.evalAt w x = b →
      (w.ord (x - algebraMap ℂ F b)).toNat ≠ 1 → b ∈ B)
    (t : ℂ → Finset (Place ℂ F))
    (ht : ∀ b ∈ B, ∀ w : Place ℂ F, w ∈ t b ↔ x ∈ w.toValuationSubring ∧ Place.evalAt w x = b)
    (p : Finset (Place ℂ F)) (hp : ∀ w : Place ℂ F, w ∈ p ↔ x ∉ w.toValuationSubring) :
    (∑ b ∈ B, ∑ w ∈ t b, (((w.ord (x - algebraMap ℂ F b)).toNat : ℤ) - 1)) +
        ∑ w ∈ p, (((w.ord x⁻¹).toNat : ℤ) - 1) =
      2 * (Module.finrank ℂ ↥(regularDifferentials ℂ F) : ℤ) - 2 +
        2 * (Module.finrank (↥(adjoin ℂ ({x} : Set F))) F : ℤ) := by
  exact RiemannHurwitzByValue.sum_ramification_evalAt_eq htr B hB t ht p hp

end AlgebraicCurves.Places.Proofs.Place_sum_ramification_evalAt_eq
end ProofImplementation

open _root_.IsDedekindDomain.HeightOneSpectrum in
attribute [-instance]
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward
  AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.Pic0.instModuleZModTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instSMulTorsion
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
  AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK
  AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar
  AlgebraicCurve.Place.kw_ffgc_finiteDimensional_adicCompletion
  AlgebraicCurve.Place.kw_ffgc_isScalarTower_integersIntegersCompletion
  ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers
  AlgebraicCurve.Place.kw_ffgc_continuousSMul_adicCompletionComap
  AlgebraicCurve.Place.kw_ffgc_isScalarTower_integersCompletionCompletion
  instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal
  AlgebraicCurve.instHasCanonicalLocalResidueK
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.instHasLocalResidue
  AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver
  AlgebraicCurve.HasSeparableResidue.of_perfectField
  instIsLocalHom_restrictSubringHom
  AlgebraicCurve.instHasCanonicalLocalResidueKStar
  ModularCurve.KwNo6Pin.isLocalRing_completion
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
  AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv
  AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single
  AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
  AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
  AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom
  AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
  AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.mulAdele_apply
  AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one
  AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe
  AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
  AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
  AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec
  AlgebraicCurve.PoleDivisorPackage.mk.injEq

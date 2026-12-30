/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Geometry.FundamentalIdentityAlong
public import Nyll.AlgebraicCurves.Places.Orders.FinsetOrdSubAlgebraMapEqOne
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental

import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral
import Nyll.AlgebraicCurves.Places.Ramification.FiniteRamification
import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexEqFinrank

/-!
# Generating the common field by two maps

A finite cover of curves over an algebraically closed field has an
unramified fibre disjoint from any prescribed finite exceptional set.
If both maps factor through the cover, joint injectivity on this fibre
forces its degree to be one.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_subfieldClosure_range_union_eq_top_of_restrictAlong_injOn
open _root_.AlgebraicCurve.Place in
open _root_.IsDedekindDomain.HeightOneSpectrum in
attribute [-instance]
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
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
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd
  AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply
  AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one
  AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
  AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
attribute [-simp] AlgebraicCurve.kaehlerResidueTermKFam_apply
  AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec
  AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
  AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule

universe u

open AlgebraicCurve
open scoped IntermediateField

namespace FFGEN

theorem eq_of_ord_sub_pos {K F : Type*} [Field K] [Field F] [Algebra K F] (P : Place K F) (x : F)
  {c c' : K}
    (hc : 0 < P.ord (x - algebraMap K F c)) (hc' : 0 < P.ord (x - algebraMap K F c')) : c = c' := by
  open Place_exists_finset_forall_ord_sub_algebraMap_eq_one_of_ord_pos.CritFin in
    exact eq_of_ord_sub_algebraMap_pos P hc hc'

private theorem degree_one {K L : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
    (M : IntermediateField K L) [FiniteDimensional M L]
    (S : Set (Place K L)) (finite : S.Finite)
    (separates : ∀ v w : Place K L, v ∉ S → w ∉ S → v.restrict M = w.restrict M → v = w) :
    Module.finrank M L = 1 := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have : Algebra.IsIntegral M L := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable M L := Algebra.IsSeparable.of_integral _ _
  obtain ⟨x, tr, fd, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := L)
  obtain ⟨p, _⟩ := Place.exists_ord_neg_of_transcendental x tr
  have := IsCurveOver.infinite_places p
  let bad := ⋃ w ∈ S, ((w.restrict M).fiber L : Set (Place K L))
  have saturated : bad.Finite := finite.biUnion fun w _ => ((w.restrict M).fiber L).finite_toSet
  have ram := finite_setOf_ramificationIndex_ne_one (K := K) (F := M) (F' := L)
  obtain ⟨v, good⟩ := (saturated.union ram).exists_notMem
  have misses (w : Place K L) (eq : w.restrict M = v.restrict M) : w ∉ S :=
    fun hw => good (.inl (Set.mem_biUnion hw (Place.mem_fiber.mpr eq.symm)))
  have simple : v.ramificationIndex M = 1 :=
    Classical.byContradiction fun ne => good (.inr ne)
  have base := v.deg_restrict_eq_one_of_deg_eq_one (F := M)
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have total := (v.restrict M).sum_ramificationIndex_eq_finrank (F' := L)
    ((v.restrict M).isRational_iff_deg_eq_one.mpr base)
    (fun w _ => w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w))
  have unique (w : Place K L) (hw : w ∈ (v.restrict M).fiber L) : w = v :=
    separates w v (misses w (Place.mem_fiber.mp hw)) (misses v rfl) (Place.mem_fiber.mp hw)
  rw [Finset.sum_eq_single_of_mem v (v.restrict_mem_fiber (F := M))
    (fun w hw ne => (ne (unique w hw)).elim), simple] at total
  exact_mod_cast total.symm

end FFGEN

theorem _root_.AlgebraicCurve.Place.subfieldClosure_range_union_eq_top_of_restrictAlong_injOn
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {F F' : Type u} [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [Field F'] [Algebra K F'] [IsCurveOver K F'] [Algebra.EssFiniteType K F']
    (φ₀ φ₁ : F →ₐ[K] F') (h₀ : φ₀.toRingHom.IsIntegral) (h₁ : φ₁.toRingHom.IsIntegral)
    (S : Set (Place K F')) (hS : S.Finite)
    (hinj : ∀ P P' : Place K F', P ∉ S → P' ∉ S →
      P.restrictAlong φ₀ h₀ = P'.restrictAlong φ₀ h₀ → P.restrictAlong φ₁ h₁ = P'.restrictAlong φ₁
        h₁ → P = P') :
    Subfield.closure (Set.range φ₀ ∪ Set.range φ₁) = ⊤ := by
  let C := Subfield.closure (Set.range φ₀ ∪ Set.range φ₁)
  have left (x : F) : φ₀ x ∈ C := Subfield.subset_closure (.inl ⟨x, rfl⟩)
  have right (x : F) : φ₁ x ∈ C := Subfield.subset_closure (.inr ⟨x, rfl⟩)
  let M : IntermediateField K F' := C.toIntermediateField fun a => by
    rw [← φ₀.commutes a]
    exact left _
  have finite : Module.Finite M F' := by
    let : Algebra F F' := algebraAlong φ₀
    let : Algebra F M := (φ₀.toRingHom.codRestrict M.toSubring left).toAlgebra
    have : IsScalarTower F M F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Module.Finite F F' := finiteAlong_of_isIntegral φ₀ h₀
    exact Module.Finite.of_restrictScalars_finite F M F'
  have one : Module.finrank M F' = 1 := by
    apply FFGEN.degree_one M S hS
    intro v w hv hw same
    have agree (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (inside : ∀ x, φ x ∈ M) :
        v.restrictAlong φ hφ = w.restrictAlong φ hφ := by
      apply Place.ext
      apply ValuationSubring.ext
      intro x
      let z : M := ⟨φ x, inside x⟩
      change z ∈ (v.restrict M).toValuationSubring ↔ z ∈ (w.restrict M).toValuationSubring
      rw [same]
    exact hinj v w hv hw (agree φ₀ h₀ left) (agree φ₁ h₁ right)
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).surjective y
  exact z.property
end AlgebraicCurves.Places.Proofs.Place_subfieldClosure_range_union_eq_top_of_restrictAlong_injOn
end ProofImplementation

attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq
  AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply
  AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec
  AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
  AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule

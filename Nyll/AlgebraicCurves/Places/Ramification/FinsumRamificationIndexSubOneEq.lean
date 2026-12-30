/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.LinearAlgebra.Dimension.Free
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDifferentialsEqGenus
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsTranscendental
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.Places.Degree.DegNeZeroFiniteDimensionalAdjoin
public import Nyll.AlgebraicCurves.Geometry.NonzeroDifferential
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.TwoMulGenusSubTwoEqDegreeCanonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Divisors.Principal.InstHasCanonicalDivisorRatFuncPerfectField
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusRatFuncEqZeroPerfectField
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed
public import Nyll.AlgebraicCurves.Divisors.Principal.DegreeCanonicalDivisorEq
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Nyll.AlgebraicCurves.Places.Ramification.FinsumRamificationIndexRatFuncSubOneEq
import Nyll.AlgebraicCurves.Places.Ramification.TamePlaceStabilizer

/-! # Ramification of the rational map defined by a transcendental function -/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Finsum_ramificationIndexAlong_sub_one_eq
attribute [-instance] AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
attribute [-simp] AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq
  AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open AlgebraicCurve IntermediateField

namespace RHEtower

section Tower

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
variable {F : Type*} [Field F] [Algebra K F]
variable {f : F}

private theorem simple_generator (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    (t : L) : adjoin K {AdjoinSimple.gen K t} = ⊤ := by
  apply IntermediateField.lift_injective
  rw [lift_adjoin_simple, lift_top]
  rfl

omit [IsAlgClosed K] [CharZero K] in
theorem transcendental_gen (htr : Transcendental K f) :
    Transcendental K (⟨f, IntermediateField.mem_adjoin_simple_self K f⟩ :
      ↥(IntermediateField.adjoin K ({f} : Set F))) := by
  exact fun algebraic => htr (algebraic.algHom (adjoin K {f}).val)

omit [IsAlgClosed K] [CharZero K] in
theorem generator_adjoin' (f : F) :
    ∀ y : ↥(IntermediateField.adjoin K ({f} : Set F)), ∃ pn pd : Polynomial K,
      y = Polynomial.aeval
          (⟨f, IntermediateField.mem_adjoin_simple_self K f⟩ :
            ↥(IntermediateField.adjoin K ({f} : Set F))) pn
        / Polynomial.aeval
          (⟨f, IntermediateField.mem_adjoin_simple_self K f⟩ :
            ↥(IntermediateField.adjoin K ({f} : Set F))) pd := by
  intro y
  exact (mem_adjoin_simple_iff K y).mp
    (show y ∈ adjoin K {AdjoinSimple.gen K f} by rw [simple_generator]; exact mem_top)

theorem finiteDimensional_top (K' L : Type*) [Field K'] [Field L] [Algebra K' L] :
    FiniteDimensional (↥(⊤ : IntermediateField K' L)) L := by
  exact FiniteDimensional.of_finrank_pos
    (by rw [IntermediateField.finrank_top]; exact Nat.zero_lt_one)

omit [IsAlgClosed K] [CharZero K] in
theorem finiteDimensional_adjoin_gen' (f : F) :
    FiniteDimensional
      (↥(IntermediateField.adjoin K
        ({(⟨f, IntermediateField.mem_adjoin_simple_self K f⟩ :
            ↥(IntermediateField.adjoin K ({f} : Set F)))} :
          Set (↥(IntermediateField.adjoin K ({f} : Set F))))))
      (↥(IntermediateField.adjoin K ({f} : Set F))) := by
  change FiniteDimensional (adjoin K {AdjoinSimple.gen K f}) (adjoin K {f})
  rw [simple_generator]
  exact finiteDimensional_top K _

theorem essFiniteType_ratFunc (K' : Type*) [Field K'] :
    Algebra.EssFiniteType K' (RatFunc K') := by
  exact essFiniteType_of_finiteDimensional_adjoin_simple
    (K := K') (x := RatFunc.X) (F := RatFunc K') (by
      rw [RatFunc.adjoin_X]
      exact finiteDimensional_top K' _)

/-- The rational coordinate on the simple field is the chosen generator. -/
noncomputable def adjoinEquivRatFunc (htr : Transcendental K f) :
    (↥(IntermediateField.adjoin K ({f} : Set F))) ≃ₐ[K] RatFunc K :=
  (RatFunc.algEquivOfTranscendental f htr).symm

end Tower

section Heads

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
variable {F : Type*} [Field F] [Algebra K F]
variable {f : F} (htr : Transcendental K f)

local notation "E" => (IntermediateField.adjoin K (Set.singleton f) : Type _)

omit [IsAlgClosed K] in
private theorem separating :
    Algebra.IsSeparable (adjoin K {AdjoinSimple.gen K f}) E := by
  have : FiniteDimensional (adjoin K {AdjoinSimple.gen K f}) E :=
    finiteDimensional_adjoin_gen' f
  have : CharZero (adjoin K {AdjoinSimple.gen K f}) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  exact Algebra.IsSeparable.of_integral _ _

omit [IsAlgClosed K] in
include htr in
theorem isCurveOver_E : IsCurveOver K E :=
  isCurveOver_of_transcendental (transcendental_gen htr) (finiteDimensional_adjoin_gen' f)
    (separating (K := K) (f := f))

omit [IsAlgClosed K] [CharZero K] in
theorem essFiniteType_E : Algebra.EssFiniteType K E :=
  essFiniteType_of_finiteDimensional_adjoin_simple (finiteDimensional_adjoin_gen' f)

omit [IsAlgClosed K] in
include htr in
theorem hasCanonicalDivisor_E :
    haveI : IsCurveOver K E := isCurveOver_E htr
    HasCanonicalDivisor (K := K) (F := E) :=
  by
    have := isCurveOver_E htr
    have := essFiniteType_E (K := K) (f := f)
    exact hasCanonicalDivisor_of_isCurveOver

include htr in
theorem genus_E_eq_zero :
    haveI : IsCurveOver K E := isCurveOver_E htr
    haveI : HasCanonicalDivisor (K := K) (F := E) := hasCanonicalDivisor_E htr
    genus K E = 0 := by
  have : IsCurveOver K E := isCurveOver_E htr
  have : HasCanonicalDivisor (K := K) (F := E) := hasCanonicalDivisor_E htr
  have := essFiniteType_E (K := K) (f := f)
  exact genus_eq_genusFF_of_essFiniteType.trans
      ((genusFF_eq_of_algEquiv (adjoinEquivRatFunc htr)).trans
        (genusFF_ratFunc_eq_zero_of_isAlgClosed K))

end Heads

end RHEtower

open RHEtower in
theorem _root_.AlgebraicCurve.finsum_ramificationIndexAlong_sub_one_eq
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {F : Type*} [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    {f : F} (htr : Transcendental K f)
    [FiniteDimensional (↥(adjoin K ({f} : Set F))) F] :
    (∑ᶠ w : Place K F, ((Place.ramificationIndexAlong (adjoin K ({f} : Set F)).val w : ℤ) - 1)) =
      2 * (Module.finrank K ↥(regularDifferentials K F) : ℤ) - 2 +
      2 * (Module.finrank (↥(adjoin K ({f} : Set F))) F : ℤ) := by
  let E := adjoin K {f}
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have sep : Algebra.IsSeparable E F := Algebra.IsSeparable.of_integral _ _
  have base : genusFF K E = 0 :=
    (genusFF_eq_of_algEquiv (adjoinEquivRatFunc htr)).trans
      (genusFF_ratFunc_eq_zero_of_isAlgClosed K)
  have tame (w : Place K F) : (w.ramificationIndex E : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (w.ramificationIndex_pos (F := E)).ne'
  have index (w : Place K F) : w.ramificationIndexAlong E.val = w.ramificationIndex E :=
    Place.ramificationIndexAlong_eq_of_toRingHom_eq_algebraMap E.val rfl w
  have dimension : Module.finrank K ↥(regularDifferentials K F) = genusFF K F :=
    (finite_and_finrank_regularDifferentials_eq_genus (K := K) (F := F)).2.trans
      genus_eq_genusFF_of_essFiniteType
  erw [dimension]
  exact finsum_ramificationIndex_of_genus_zero (E := ↥E) (L := F) (transcendental_gen htr)
    (finiteDimensional_adjoin_gen' f) base tame

end AlgebraicCurves.Places.Proofs.Finsum_ramificationIndexAlong_sub_one_eq
end ProofImplementation

open _root_.IsDedekindDomain.HeightOneSpectrum in
open _root_.AlgebraicCurve.Place in
attribute [-instance]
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
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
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
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
attribute [-simp] AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

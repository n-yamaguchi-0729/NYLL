/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Ramification.FiniteRamification
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Orders.FinsetOrdSubAlgebraMapEqOne
public import Nyll.AlgebraicCurves.Places.Degree.CardFiberAlongLeFinrankAlongIff

/-! # Fibres of deficient cardinality and the branch locus -/

public section

namespace AlgebraicCurve.Place

/-- A separable cover has fewer geometric points precisely over the ramification locus. -/
theorem deficientFibers_eq_image_ramification
    {K F F' : Type*} [Field K] [IsAlgClosed K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [IsCurveOver K F'] [Algebra.EssFiniteType K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ)
    (hsep : SeparableAlong K φ) :
    {v : Place K F | (fiberAlong φ hφ v).card ≠ finrankAlong K φ} =
      (fun w : Place K F' => w.restrictAlong φ hφ) ''
        {w | w.ramificationIndexAlong φ ≠ 1} := by
  ext v
  have criterion := (card_fiberAlong_le_finrankAlong_and_iff φ hφ hfin hsep v).2
  constructor
  · intro deficit
    by_contra outside
    apply deficit
    apply criterion.mpr
    intro w hw
    by_contra ramified
    exact outside ⟨w, ramified, mem_fiberAlong.mp hw⟩
  · rintro ⟨w, ramified, above⟩ full
    exact ramified (criterion.mp full w (mem_fiberAlong.mpr above))

theorem finite_setOf_card_fiberAlong_ne_finrankAlong
    {K F F' : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field F'] [Algebra K F]
      [Algebra K F']
    [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K F'] [Algebra.EssFiniteType K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ) :
    {P : Place K F | (Place.fiberAlong φ hφ P).card ≠ finrankAlong K φ}.Finite := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Module.Finite F F' := hfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have sep : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_integral F F'
  rw [deficientFibers_eq_image_ramification φ hφ hfin sep]
  exact (finite_setOf_ramificationIndex_ne_one (K := K) (F := F) (F' := F')).image
    (fun w : Place K F' => w.restrictAlong φ hφ)

end AlgebraicCurve.Place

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

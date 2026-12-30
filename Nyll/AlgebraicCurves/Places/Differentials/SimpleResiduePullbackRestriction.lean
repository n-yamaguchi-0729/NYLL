/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdNonnegDEqSmulD
public import Nyll.AlgebraicCurves.Places.Evaluation.PlaceValueRestrictAlong
import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd

/-! # Pulling back a simple residue along a map of valued fields

After multiplication by the target parameter, the pullback coefficient
factors into the image of the source pole coefficient and the logarithmic
derivative of the transported parameter. Its residue is the signed order
of that parameter, including when the characteristic divides the index.
-/

@[expose] public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

theorem pullback_pole_and_residue_of_values
    {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E] [PerfectField K]
    {x : E} (tr : Transcendental K x)
    (finite : FiniteDimensional (IntermediateField.adjoin K ({x} : Set E)) E)
    (φ : F →ₐ[K] E) (v : Place K F) (w : Place K E)
    (regular : ∀ f : F, f ∈ v.toValuationSubring → φ f ∈ w.toValuationSubring)
    (values : ∀ f : F, ∀ a : K, v.HasValue f a → w.HasValue (φ f) a)
    (ω : Ω[F⁄K]) :
    (v.IsRegularAt ω → w.IsRegularAt (Differential.pullbackAlong φ ω)) ∧
      (v.HasSimplePoleAt ω → w.HasSimplePoleAt (Differential.pullbackAlong φ ω)) ∧
      (∀ r : K, v.HasSimpleResidue ω r → w.HasSimpleResidue (Differential.pullbackAlong φ ω)
        ((w.ord (φ v.uniformizer) : K) * r)) := by
  have : FiniteDimensional (IntermediateField.adjoin K ({x} : Set E)) E := finite
  have : Algebra.EssFiniteType K E := essFiniteType_of_finiteDimensional_adjoin_simple finite
  have : IsCurveOver K E := isCurveOver_of_transcendental_of_perfectField tr finite
  have : w.DCoordGenerates := dCoordGenerates_of_isCurveOver w
  let t := φ v.uniformizer
  let c := w.differentialCoeff (D K E t)
  have nz : t ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr v.uniformizer_ne_zero
  have integral : c ∈ w.toValuationSubring :=
    w.differentialCoeff_D_mem_of_mem (regular _ v.uniformizer_mem_toValuationSubring)
  have log : w.HasValue (w.uniformizer * c / t) (w.ord t : K) :=
    mul_diffCoeff_D_div_hasValue_intCast_ord x w w.ord_uniformizer nz
  have expansion (f : F) : Differential.pullbackAlong φ (f • v.dCoord) = (φ f * c) • w.dCoord := by
    rw [Differential.pullbackAlong_smul, v.dCoord_eq, Differential.pullbackAlong_D, mul_smul]
    exact congrArg (fun η => φ f • η) (w.differentialCoeff_smul_dCoord (D K E t)).symm
  have normalized (f : F) :
      w.uniformizer * (φ f * c) = (w.uniformizer * c / t) * φ (v.uniformizer * f) := by
    rw [map_mul, ← mul_assoc (w.uniformizer * c / t), div_mul_cancel₀ _ nz,
      mul_assoc, mul_comm c]
  constructor
  · rintro ⟨f, mem, rfl⟩
    exact ⟨_, mul_mem (regular f mem) integral, expansion f⟩
  constructor
  · rintro ⟨f, mem, rfl⟩
    refine ⟨_, ?_, expansion f⟩
    rw [normalized]
    exact mul_mem log.mem (regular _ mem)
  · rintro r ⟨f, rfl, value⟩
    refine ⟨_, expansion f, ?_⟩
    rw [normalized]
    exact log.mul (values _ r value)

theorem isRegularAt_and_hasSimplePoleAt_and_hasSimpleResidue_mul_pullbackAlong_restrictAlong
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [PerfectField K]
    {x' : F'} (htr' : Transcendental K x') (hfd' : FiniteDimensional ↥(IntermediateField.adjoin K
      ({x'} : Set F')) F')
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : AlgebraicCurve.Place K F') (ω : Ω[F⁄K]) :
    ((w.restrictAlong φ hφ).IsRegularAt ω → w.IsRegularAt
      (AlgebraicCurve.Differential.pullbackAlong φ ω)) ∧
    ((w.restrictAlong φ hφ).HasSimplePoleAt ω → w.HasSimplePoleAt
      (AlgebraicCurve.Differential.pullbackAlong φ ω)) ∧
    (∀ r : K, (w.restrictAlong φ hφ).HasSimpleResidue ω r →
      w.HasSimpleResidue (AlgebraicCurve.Differential.pullbackAlong φ ω) ((w.ramificationIndexAlong
        φ : K) * r)) := by
  have order : w.ord (φ (w.restrictAlong φ hφ).uniformizer) =
      (w.ramificationIndexAlong φ : ℤ) := by
    rw [ord_restrictAlong φ hφ, ord_uniformizer, mul_one]
  have result := pullback_pole_and_residue_of_values htr' hfd' φ (w.restrictAlong φ hφ) w
    (fun _ h => h) (fun f r => (w.hasValue_restrictAlong_iff φ hφ f r).mp) ω
  rwa [order, Int.cast_natCast] at result

end AlgebraicCurve.Place

open AlgebraicCurve.IsCurveOver in
attribute [-instance]
  instNontrivialKaehler
  instFreeKaehler
  toHasPrincipalDivisors
  instFiniteResidue
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
open _root_.AlgebraicCurve.RationalFunctionField in
attribute [-instance]
  instNontrivialInftyValueGroup

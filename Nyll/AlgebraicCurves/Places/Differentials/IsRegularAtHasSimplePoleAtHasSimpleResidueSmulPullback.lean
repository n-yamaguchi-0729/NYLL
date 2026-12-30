/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdNonnegDEqSmulD
public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearValue
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
import Nyll.AlgebraicCurves.Places.Differentials.SimpleResiduePullbackRestriction

/-! # Transporting simple poles by a base-linear field automorphism -/

@[expose] public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

theorem isRegularAt_and_hasSimplePoleAt_and_hasSimpleResidue_smul_pullbackAlong_of_algEquiv
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F)
    (σ : F ≃ₐ[K] F) (v : AlgebraicCurve.Place K F) (ω : Ω[F⁄K]) :
    (v.IsRegularAt ω →
        (AlgebraicCurve.SemilinearAut.ofAlgAut σ • v).IsRegularAt
          (AlgebraicCurve.Differential.pullbackAlong σ.toAlgHom ω)) ∧
    (v.HasSimplePoleAt ω →
        (AlgebraicCurve.SemilinearAut.ofAlgAut σ • v).HasSimplePoleAt
          (AlgebraicCurve.Differential.pullbackAlong σ.toAlgHom ω)) ∧
    (∀ r : K, v.HasSimpleResidue ω r →
        (AlgebraicCurve.SemilinearAut.ofAlgAut σ • v).HasSimpleResidue
          (AlgebraicCurve.Differential.pullbackAlong σ.toAlgHom ω) r) := by
  let g := SemilinearAut.ofAlgAut σ
  have regular (f : F) (h : f ∈ v.toValuationSubring) : g • f ∈ (g • v).toValuationSubring := by
    rw [integral_iff_order, SemilinearAut.ord_smul]
    exact v.ord_nonneg_of_mem h
  have values (f : F) (r : K) (h : v.HasValue f r) : (g • v).HasValue (g • f) r := by
    exact h.semilinear_smul g
  have image : (g • v).ord (σ.toAlgHom v.uniformizer) = 1 :=
    (SemilinearAut.ord_smul g v v.uniformizer).trans v.ord_uniformizer
  have result := pullback_pole_and_residue_of_values htr hfd σ.toAlgHom v (g • v)
    regular values ω
  simpa only [image, Int.cast_one, one_mul] using result

end AlgebraicCurve.Place

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.IsCurveOver.instNontrivialKaehler
  AlgebraicCurve.IsCurveOver.instFreeKaehler
  AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors
  AlgebraicCurve.IsCurveOver.instFiniteResidue
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup

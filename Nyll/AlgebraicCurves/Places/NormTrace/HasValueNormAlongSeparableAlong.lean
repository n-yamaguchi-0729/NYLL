/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.NormTrace.EvalAtNormEqProdFiber

/-! # The norm value formula for a specified embedding -/

public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.hasValue_norm_along_of_separableAlong {K F F' : Type*} [Field
  K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ)
    (v : Place K F) (g : F') (a : Place K F' → Kˣ)
    (ha : ∀ w ∈ Place.fiberAlong φ hφ v, w.HasValue g (a w)) :
    let := algebraAlong φ
    v.HasValue (Algebra.norm F g)
      (∏ w ∈ Place.fiberAlong φ hφ v,
        (a w : K) ^ (w.ramificationIndexAlong φ * w.inertiaDegAlong φ hφ)) := by
  intro inducedAlgebra
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have : FiniteDimensional F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  exact v.hasValue_norm_of_fiber g (fun w => (a w : K)) ha

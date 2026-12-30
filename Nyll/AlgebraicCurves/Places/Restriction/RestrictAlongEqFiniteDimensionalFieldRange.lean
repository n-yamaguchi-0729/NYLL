module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Place exists restrict Along eq of finite Dimensional field Range
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_restrictAlong_eq_of_finiteDimensional_fieldRange

theorem _root_.AlgebraicCurve.Place.exists_restrictAlong_eq_of_finiteDimensional_fieldRange {K F F'
  : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (hφ :
  φ.toRingHom.IsIntegral) [FiniteDimensional φ.fieldRange F'] [Algebra.IsSeparable φ.fieldRange F']
  (v : AlgebraicCurve.Place K F) :
    ∃ w : AlgebraicCurve.Place K F', w.restrictAlong φ hφ = v :=
  by
    let := AlgebraicCurve.algebraAlong φ
    have := AlgebraicCurve.isScalarTower_along φ
    have := AlgebraicCurve.isIntegral_along φ hφ
    have finite : Module.Finite F F' := by
      have inc : (algebraMap φ.fieldRange F').Finite :=
        RingHom.finite_algebraMap.mpr inferInstance
      change φ.toRingHom.Finite
      exact inc.comp φ.equivFieldRange.toRingEquiv.finite
    exact AlgebraicCurve.Place.exists_restrict_eq (M := F') v
end AlgebraicCurves.Places.Proofs.Place_exists_restrictAlong_eq_of_finiteDimensional_fieldRange
end ProofImplementation

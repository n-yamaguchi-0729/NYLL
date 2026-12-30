module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardNormFormulaSeparable

/-!
# Norm Formula Along of separable Along
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.NormFormulaAlong_of_separableAlong

open AlgebraicCurve

noncomputable section

theorem _root_.AlgebraicCurve.normFormulaAlong_of_separableAlong {K F F' : Type*} [Field K] [Field
  F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →ₐ[K] F') [HasPrincipalDivisors K F'] (hfin : FiniteAlong K φ)
    (hsep : SeparableAlong K φ) : NormFormulaAlong K φ hfin :=
  @Divisor.pushforwardNormFormula_of_finiteSeparable K F F' _ _ _ _ _
    (algebraAlong φ) (isScalarTower_along φ) hfin hsep

end
end AlgebraicCurves.Divisors.Proofs.NormFormulaAlong_of_separableAlong
end ProofImplementation

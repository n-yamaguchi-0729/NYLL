/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardPullbackFinite

/-!
Pullback followed by pushforward on the Picard group is multiplication by the extension degree.
-/

public section

namespace AlgebraicCurve.Pic0

theorem pushforwardHom_pullbackHom {K F F' : Type*} [Field K] [Field F]
    [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F'] [Module.Finite F F']
    [SumRamificationInertia K F F'] (H : Divisor.PushforwardNormFormula K F F')
    (x : Pic0 K F) : Pic0.pushforwardHom K F F' H (Pic0.pullbackHom F' x) =
    (Module.finrank F F' : ℤ) • x := by
  refine Quotient.inductionOn x fun D => ?_
  change Pic0.mk (Pic0.pushforwardDegZeroHom F (Pic0.pullbackDegZeroHom F' D)) =
    (Module.finrank F F' : ℤ) • Pic0.mk D
  rw [Pic0.zsmul_mk]
  exact congrArg Pic0.mk (Subtype.ext (Divisor.pushforward_pullback_of_finite (D : Divisor K F)))

end AlgebraicCurve.Pic0

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Pic0.Transport
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PushforwardAlongSmul

/-!
Pushforward of degree-zero Picard classes commutes with intertwined semilinear actions.
-/

public section

namespace AlgebraicCurve.Pic0

open SemilinearAut

theorem pushforwardAlongHom_smul
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K φ) (hN : NormFormulaAlong K φ hfin)
    (hgg' : IntertwinesAlong φ.toRingHom g g') (x : Pic0 K F') :
    Pic0.pushforwardAlongHom φ hφ hfin hN (g' • x) =
      g • Pic0.pushforwardAlongHom φ hφ hfin hN x := by
  let push := Pic0.pushforwardAlongDegZero φ hφ
  let sourceAction := SemilinearAut.degZeroSMulHom g'
  let targetAction := SemilinearAut.degZeroSMulHom g
  have liftSemiconj : Function.Semiconj push sourceAction targetAction := fun D =>
    Subtype.ext (SemilinearAut.pushforwardAlong_smul φ hφ hgg' (D : Divisor K F'))
  refine Quotient.inductionOn x fun D => ?_
  change Pic0.mk (push (sourceAction D)) = Pic0.mk (targetAction (push D))
  exact congrArg Pic0.mk (liftSemiconj D)

end AlgebraicCurve.Pic0

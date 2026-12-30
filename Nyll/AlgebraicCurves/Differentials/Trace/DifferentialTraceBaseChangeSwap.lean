/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Trace.DifferentialPullbackTraceAlongEqTraceAlongPullback
public import Nyll.AlgebraicCurves.Differentials.Maps.DifferentialPullbackComp

/-! # Exchanging the two maps of a differential correspondence -/

public section

namespace AlgebraicCurve.Differential

theorem pullbackAlong_traceAlong_pullbackAlong_eq_traceAlong_pullbackAlong_pullbackAlong_of_swap
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (α β : F →ₐ[K] F') (hα : SeparableAlong K α) (_hβ : SeparableAlong K β)
    (w : F ≃ₐ[K] F) (w' : F' ≃ₐ[K] F')
    (hswapα : ∀ x : F, w' (α x) = β (w x)) (hswapβ : ∀ x : F, w' (β x) = α (w x))
    (ω : Ω[F⁄K]) :
    Differential.pullbackAlong w.toAlgHom (Differential.traceAlong α (Differential.pullbackAlong β
      ω)) =
      Differential.traceAlong β (Differential.pullbackAlong α (Differential.pullbackAlong
        w.toAlgHom ω)) := by
  have square : w'.toAlgHom.comp β = α.comp w.toAlgHom := AlgHom.ext hswapβ
  have action := pullbackAlong_traceAlong_eq_traceAlong_pullbackAlong_of_algEquiv
    α β w w' hswapα hα (pullbackAlong β ω)
  rw [action, ← pullbackAlong_comp, square, pullbackAlong_comp]

end AlgebraicCurve.Differential

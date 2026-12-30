/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Mathlib.FieldTheory.Perfect

/-! # Separability along embeddings of perfect fields -/

public section

namespace AlgebraicCurve

variable {K F F₁ : Type*} [Field K] [Field F] [Field F₁] [Algebra K F] [Algebra K F₁]

theorem separableAlong_of_perfectField [PerfectField F] (φ : F →ₐ[K] F₁)
    (hφ : φ.toRingHom.IsIntegral) : SeparableAlong K φ := by
  let : Algebra F F₁ := algebraAlong φ
  have : Algebra.IsIntegral F F₁ := isIntegral_along φ hφ
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

theorem separableAlong_of_charZero [CharZero F] (φ : F →ₐ[K] F₁)
    (hφ : φ.toRingHom.IsIntegral) : SeparableAlong K φ :=
  separableAlong_of_perfectField φ hφ

end AlgebraicCurve

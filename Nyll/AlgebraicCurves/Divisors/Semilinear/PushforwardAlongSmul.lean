/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PushforwardSmul

/-! # Equivariance of divisor pushforward along an embedding -/

public section

namespace AlgebraicCurve.SemilinearAut

theorem pushforwardAlong_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hgg' : IntertwinesAlong φ.toRingHom g g') (D : Divisor K F') :
    Divisor.pushforwardAlong φ hφ (g' • D) = g • Divisor.pushforwardAlong φ hφ D :=
  @pushforward_smul K F F' _ _ _ _ _ (algebraAlong φ) (isScalarTower_along φ)
    (isIntegral_along φ hφ) g g' hgg' D

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pushforwardAlong_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.pushforwardAlong_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pushforwardAlong_smul

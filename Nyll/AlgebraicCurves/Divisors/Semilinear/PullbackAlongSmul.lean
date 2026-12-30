/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PullbackSmul

/-! # Equivariance of divisor pullback along an embedding -/

public section

namespace AlgebraicCurve.SemilinearAut

theorem pullbackAlong_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    [HasPrincipalDivisors K F'] (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hgg' : IntertwinesAlong φ.toRingHom g g') (D : Divisor K F) :
    Divisor.pullbackAlong φ hφ (g • D) = g' • Divisor.pullbackAlong φ hφ D :=
  @pullback_smul K F F' _ _ _ _ _ (algebraAlong φ) (isScalarTower_along φ)
    (isIntegral_along φ hφ) g g' _ hgg' D

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pullbackAlong_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.pullbackAlong_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pullbackAlong_smul

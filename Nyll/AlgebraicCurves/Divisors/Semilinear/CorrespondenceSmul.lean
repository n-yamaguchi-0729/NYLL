/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PullbackAlongSmul
public import Nyll.AlgebraicCurves.Divisors.Semilinear.PushforwardAlongSmul

/-! # Equivariance of a divisor correspondence -/

public section

namespace AlgebraicCurve.SemilinearAut

theorem correspondence_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hψ : ψ.toRingHom.IsIntegral) (hgφ : IntertwinesAlong φ.toRingHom g g')
    (hgψ : IntertwinesAlong ψ.toRingHom g g') (D : Divisor K F) :
    Divisor.correspondence φ ψ hφ hψ (g • D) = g • Divisor.correspondence φ ψ hφ hψ D :=
  (congrArg (Divisor.pushforwardAlong ψ hψ) (pullbackAlong_smul φ hφ hgφ D)).trans
    (pushforwardAlong_smul ψ hψ hgψ (Divisor.pullbackAlong φ hφ D))

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_correspondence_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.correspondence_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_correspondence_smul

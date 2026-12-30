/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.CorrespondenceSmul

/-! # Equivariance of the induced Picard correspondence -/

public section

namespace AlgebraicCurve.SemilinearAut

theorem pic0_correspondence_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    [HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hψ : ψ.toRingHom.IsIntegral) (hFI : FundamentalIdentityAlong K φ hφ)
    (hfin : FiniteAlong K ψ) (hN : NormFormulaAlong K ψ hfin)
    (hgφ : IntertwinesAlong φ.toRingHom g g') (hgψ : IntertwinesAlong ψ.toRingHom g g')
    (c : Pic0 K F) :
    Pic0.correspondence φ ψ hφ hψ hFI hfin hN (g • c) =
      g • Pic0.correspondence φ ψ hφ hψ hFI hfin hN c := by
  let a := degZeroSMulHom g
  let d := Pic0.degZeroCorrespondence φ ψ hφ hψ hFI
  have hcomm : d.comp a = a.comp d :=
    AddMonoidHom.ext fun D => Subtype.ext (correspondence_smul φ ψ hφ hψ hgφ hgψ D.val)
  induction c using QuotientAddGroup.induction_on with
  | _ D => exact congrArg Pic0.mk (DFunLike.congr_fun hcomm D)

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pic0_correspondence_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.pic0_correspondence_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_pic0_correspondence_smul

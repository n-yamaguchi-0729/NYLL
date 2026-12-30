/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-!
Commuting divisor correspondences induce commuting maps on the degree-zero Picard group.
-/

public section

namespace AlgebraicCurve.Pic0

theorem correspondence_correspondence_comm {K F F₁ F₂ : Type*} [Field K]
    [Field F] [Field F₁] [Field F₂] [Algebra K F] [Algebra K F₁] [Algebra K F₂]
    [HasPrincipalDivisors K F₁] [HasPrincipalDivisors K F₂] (φ ψ : F →ₐ[K] F₁) (φ' ψ' : F →ₐ[K] F₂)
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (hφ' : φ'.toRingHom.IsIntegral)
    (hψ' : ψ'.toRingHom.IsIntegral) (hFI : FundamentalIdentityAlong K φ hφ) (hfin : FiniteAlong K ψ)
    (hN : NormFormulaAlong K ψ hfin) (hFI' : FundamentalIdentityAlong K φ' hφ')
    (hfin' : FiniteAlong K ψ') (hN' : NormFormulaAlong K ψ' hfin')
    (hcomm : ∀ D : Divisor K F,
      Divisor.correspondence φ ψ hφ hψ (Divisor.correspondence φ' ψ' hφ' hψ' D) =
        Divisor.correspondence φ' ψ' hφ' hψ' (Divisor.correspondence φ ψ hφ hψ D))
    (x : Pic0 K F) :
    Pic0.correspondence φ ψ hφ hψ hFI hfin hN
        (Pic0.correspondence φ' ψ' hφ' hψ' hFI' hfin' hN' x) =
      Pic0.correspondence φ' ψ' hφ' hψ' hFI' hfin' hN'
        (Pic0.correspondence φ ψ hφ hψ hFI hfin hN x) := by
  let P := Pic0.degZeroCorrespondence φ ψ hφ hψ hFI
  let Q := Pic0.degZeroCorrespondence φ' ψ' hφ' hψ' hFI'
  refine Quotient.inductionOn x fun D => ?_
  change Pic0.mk (P (Q D)) = Pic0.mk (Q (P D))
  have commuteOnDegZero : Function.Commute P Q := fun E =>
    Subtype.ext (hcomm (E : Divisor K F))
  exact congrArg Pic0.mk (commuteOnDegZero D)

end AlgebraicCurve.Pic0

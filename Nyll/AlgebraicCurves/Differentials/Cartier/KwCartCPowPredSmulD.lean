/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierFixedness

/-! # Recovering exact forms from logarithmic forms -/

public section

namespace AlgebraicCurve

open Cartier CartierLogarithmic KaehlerDifferential

theorem cartier_pow_pred_smul_D {K F : Type*} [Field K] [Field F]
    [Algebra K F] {ℓ : ℕ} [Fact ℓ.Prime] [CharP F ℓ] (t : F)
    (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ x : F,
      IsSeparable (AlgebraicCurve.PthPower.adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (AlgebraicCurve.PthPower.pthPowers F ℓ) t).natDegree = ℓ)
    (g : F) :
    AlgebraicCurve.Cartier.cartier (K := K) t hdt hspan hsep hdeg
      (g ^ (ℓ - 1) • KaehlerDifferential.D K F g) = KaehlerDifferential.D K F g := by
  have scale : g • dlog K g = D K F g := by
    rcases eq_or_ne g 0 with h | h
    · rw [h, zero_smul, map_zero]
    exact smul_inv_smul₀ h _
  have fixed : cartier t hdt hspan hsep hdeg (dlog K g) = dlog K g := by
    rcases eq_or_ne g 0 with h | h
    · rw [h, dlog_zero]
      exact map_zero (AddMonoidHom.mk' _ (cartier_add t hdt hspan hsep hdeg))
    exact cartier_dlog t hdt hspan hsep hdeg h
  calc
    _ = cartier t hdt hspan hsep hdeg (g ^ ℓ • dlog K g) := by
      rw [← pow_sub_one_mul (Fact.out : ℓ.Prime).ne_zero g, mul_smul, scale]
    _ = g • dlog K g := by rw [cartier_pow_smul, fixed]
    _ = _ := scale

end AlgebraicCurve

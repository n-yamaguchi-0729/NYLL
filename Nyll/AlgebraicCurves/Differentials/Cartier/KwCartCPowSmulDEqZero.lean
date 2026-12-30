/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierFixedness

/-! # Exact forms have zero final power coefficient -/

public section

namespace AlgebraicCurve

open Polynomial Cartier CartierLogarithmic PthPower KaehlerDifferential

theorem cartier_pow_smul_D_eq_zero {K F : Type*} [Field K] [Field F]
    [Algebra K F] {ℓ : ℕ} [Fact ℓ.Prime] [CharP F ℓ] (t : F)
    (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ x : F,
      IsSeparable (AlgebraicCurve.PthPower.adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (AlgebraicCurve.PthPower.pthPowers F ℓ) t).natDegree = ℓ)
    (g : F) {i : ℕ} (hi : i + 1 < ℓ) :
    AlgebraicCurve.Cartier.cartier (K := K) t hdt hspan hsep hdeg
      (g ^ i • KaehlerDifferential.D K F g) = 0 := by
  let A := AddMonoidHom.mk' (cartier t hdt hspan hsep hdeg)
    (cartier_add t hdt hspan hsep hdeg)
  exact annihilate_lower_digit ℓ A (cartier_exact t hdt hspan hsep hdeg) g hi

end AlgebraicCurve

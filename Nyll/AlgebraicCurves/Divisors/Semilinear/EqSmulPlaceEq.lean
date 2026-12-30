/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.EqBaseAutEq
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-! # Faithfulness over the algebraic closure of the rationals -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem eq_of_forall_smul_place_eq
    (F₀ : Type) [Field F₀] [Algebra (AlgebraicClosure ℚ) F₀] [IsCurveOver (AlgebraicClosure ℚ) F₀]
    [Algebra.EssFiniteType (AlgebraicClosure ℚ) F₀]
    (W W' : SemilinearAut (AlgebraicClosure ℚ) F₀)
    (hW : ∀ a : AlgebraicClosure ℚ, SemilinearAut.baseAut W a = a)
    (hW' : ∀ a : AlgebraicClosure ℚ, SemilinearAut.baseAut W' a = a)
    (h : ∀ P : Place (AlgebraicClosure ℚ) F₀, W • P = W' • P) :
    W = W' := by
  exact eq_of_baseAut_eq_of_forall_smul_place_eq W W'
    (RingEquiv.ext fun a => (hW a).trans (hW' a).symm) h

end AlgebraicCurve.SemilinearAut

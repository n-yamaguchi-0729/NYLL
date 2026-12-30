/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
import Nyll.AlgebraicCurves.Models.Divisors.CartierGeneratorOrder

/-! # A stalk parameter has order one -/

public section

open CategoryTheory AlgebraicGeometry

universe u v

theorem
  AlgebraicCurve.CurveModel.ord_placeOfPoint_ffEquiv_symm_algebraMap_eq_one_of_maximalIdeal_eq_span
    {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (M : AlgebraicCurve.CurveModel K L) (x : closedPoints M.C) (g : M.C.presheaf.stalk x.val)
    (hg : IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) = Ideal.span {g}) :
    (M.placeOfPoint x).ord (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
      g)) = 1 := by
  rw [← M.stalkValuationEquiv_coe x g]
  have h := M.stalkValuationEquiv_map_maximalIdeal x
  rw [hg, Ideal.map_span, Set.image_singleton] at h
  simpa only [Nat.cast_one] using
    (M.placeOfPoint x).ord_coe_of_span_eq_maximalIdeal_pow
      (r := M.stalkValuationEquiv x g) (n := 1) (h.trans (pow_one _).symm)

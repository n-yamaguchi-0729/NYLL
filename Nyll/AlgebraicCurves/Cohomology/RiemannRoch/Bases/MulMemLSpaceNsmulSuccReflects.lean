/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd

/-! # Multiplication in the filtration by a pole divisor -/

@[expose] public section

open AlgebraicCurve

theorem AlgebraicCurve.mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (m : ℕ) :
    (∀ g ∈ LSpace ((m : ℕ) • D), x * g ∈ LSpace ((m + 1) • D)) ∧
    (∀ g ∈ LSpace ((m + 1) • D), x * g ∈ LSpace ((m + 1) • D) → g ∈ LSpace (m • D)) := by
  have hxD : x ∈ LSpace D := mem_lSpace_iff_ord.mpr (Or.inr fun v => by
    rw [hD v, neg_le]
    exact le_max_right _ _)
  constructor
  · intro g hg
    rw [succ_nsmul, add_comm]
    exact mul_mem_lSpace_add hxD hg
  · intro g hg hxg
    rcases eq_or_ne g 0 with rfl | hg0
    · exact (LSpace _).zero_mem
    refine mem_lSpace_iff_ord.mpr (Or.inr fun v => ?_)
    by_cases hv : 0 ≤ v.ord x
    · have hDv : D v = 0 := (hD v).trans (max_eq_left (neg_nonpos.mpr hv))
      have hlarge := (mem_lSpace_iff_ord.mp hg).resolve_left hg0 v
      simpa only [succ_nsmul, add_apply, hDv, add_zero, zero_add] using hlarge
    · have hDv : D v = -v.ord x := (hD v).trans (max_eq_right (by omega))
      have hx0 : x ≠ 0 := fun h => hv (by rw [h, Place.ord_zero])
      have hprod := (mem_lSpace_iff_ord.mp hxg).resolve_left (mul_ne_zero hx0 hg0) v
      rw [succ_nsmul, add_apply, hDv, v.ord_mul hx0 hg0] at hprod
      omega

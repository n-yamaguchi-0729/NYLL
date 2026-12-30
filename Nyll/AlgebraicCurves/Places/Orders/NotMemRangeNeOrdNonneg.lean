/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.IntDegreeAddOneSubLeEll

import Nyll.AlgebraicCurves.Geometry.OneLeDeg

/-! # Functions with poles supported at one place -/

public section

universe u v

open AlgebraicCurve

/-- A prescribed place supports the poles of a function outside the constant field. -/
theorem AlgebraicCurve.Place.exists_not_mem_range_and_forall_ne_ord_nonneg
    (K : Type u) (F : Type v) [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (P : Place K F) :
    ∃ y : F, y ∉ Set.range (algebraMap K F) ∧ ∀ Q : Place K F, Q ≠ P → 0 ≤ Q.ord y := by
  classical
  obtain ⟨γ, hγ⟩ := AlgebraicCurve.exists_int_forall_degree_add_one_sub_le_ell K F
  let n : ℤ := max 1 (γ + 1)
  let D : Divisor K F := Finsupp.single P n
  have hn : 0 ≤ n := zero_le_one.trans (le_max_left _ _)
  have hP : (1 : ℤ) ≤ (P.deg : ℤ) := by exact_mod_cast AlgebraicCurve.one_le_deg P
  have hD : γ + 1 ≤ Divisor.degree D := by
    change γ + 1 ≤ Divisor.degree (Finsupp.single P n)
    rw [Divisor.degree_single]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right hn hP)
  have hdim : 1 < Module.finrank K (LSpace D) := by
    have h := hγ D
    change Divisor.degree D + 1 - γ ≤ (Module.finrank K (LSpace D) : ℤ) at h
    omega
  let constants := LinearMap.range (Algebra.linearMap K F)
  have hconst : Module.finrank K constants = 1 := by
    change Module.finrank K (LinearMap.range (Algebra.linearMap K F)) = 1
    rw [LinearMap.finrank_range_of_inj (f := Algebra.linearMap K F)
      (algebraMap K F).injective, Module.finrank_self]
  have hnot : ¬ LSpace D ≤ constants := fun hle =>
    hdim.not_ge (hconst ▸ Submodule.finrank_mono hle)
  obtain ⟨y, hy, hyc⟩ := Set.not_subset.mp hnot
  have hy0 : y ≠ 0 := fun h => hyc (h ▸ constants.zero_mem)
  refine ⟨y, hyc, fun Q hQ => ?_⟩
  have horder := ((mem_lSpace_iff_ord.mp hy).resolve_left hy0) Q
  change -(Finsupp.single P n Q) ≤ Q.ord y at horder
  rw [Finsupp.single_eq_of_ne hQ, neg_zero] at horder
  exact horder

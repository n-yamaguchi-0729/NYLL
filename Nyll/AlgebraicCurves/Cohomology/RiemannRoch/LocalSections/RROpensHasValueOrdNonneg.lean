/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceOrdSubEqOneHasValueCurve

/-! Interpolation with nonnegative orders. -/

public section

namespace AlgebraicCurve.RROpens

universe u v

theorem exists_forall_hasValue_forall_ord_nonneg
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [IsCurveOver K F] (Kc : Divisor K F) (g : ℕ)
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    (E : Finset (Place K F)) (c : Place K F → K) (hc : ∀ e ∈ E, c e ≠ 0)
    (P₀ : Place K F) (hP₀ : P₀ ∉ E) :
    ∃ h : F, h ≠ 0 ∧ (∀ e ∈ E, e.HasValue h (c e)) ∧
      ∀ v : Place K F, v ≠ P₀ → 0 ≤ v.ord h := by
  classical
  rcases E.eq_empty_or_nonempty with empty | ⟨z, hz⟩
  · subst E
    exact ⟨1, one_ne_zero, fun _ h => (Finset.notMem_empty _ h).elim,
      fun v _ => v.ord_one.ge⟩
  let D : Divisor K F := Finsupp.single P₀ (2 * (g : ℤ) + E.card)
  have size : 2 * (g : ℤ) + E.card ≤ D.degree + 1 := by
    unfold D
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
    omega
  have free (v) (h : v ≠ P₀) : D v = 0 := Finsupp.single_eq_of_ne h
  obtain ⟨f, hf, values⟩ := weighted_interpolation_of_dimension_formula hRR D E
    (fun _ => 1) (fun v hv =>
      ⟨one_ne_zero, v.ord_one.trans (free v (fun eq => hP₀ (eq ▸ hv))).symm⟩) size c
  simp only [one_mul] at values
  have nz := (values z hz).ne_zero (hc z hz)
  refine ⟨f, nz, values, fun v neq => ?_⟩
  simpa only [free v neq, neg_zero] using (mem_lSpace_iff_ord.mp hf).resolve_left nz v

end AlgebraicCurve.RROpens

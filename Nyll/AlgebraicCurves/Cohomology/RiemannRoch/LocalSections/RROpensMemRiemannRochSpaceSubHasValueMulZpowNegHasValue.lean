/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceOrdSubEqOneHasValueCurve

/-! Weighted values of sections with prescribed poles. -/

public section

namespace AlgebraicCurve.RROpens

universe u v

theorem exists_mem_riemannRochSpace_sub_hasValue_mul_zpow_neg_forall_hasValue
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [IsCurveOver K F] (Kc : Divisor K F) (g : ℕ)
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    (D : Divisor K F)
    (Z : Finset (Place K F)) (hZ : ∀ z ∈ Z, D z = 0) (c : Place K F → K)
    (P₀ : Place K F) (hP₀Z : P₀ ∉ Z) (hP₀D : D P₀ = 0)
    (x : F) (hx : P₀.ord x = 1) (m : ℕ) (c₀ : K)
    (hdeg : 2 * (g : ℤ) + m + Z.card ≤ Divisor.degree D) :
    ∃ f : F, f ∈ riemannRochSpace (D - Finsupp.single P₀ (m : ℤ)) ∧
      P₀.HasValue (f * x ^ (-(m : ℤ))) c₀ ∧ ∀ z ∈ Z, z.HasValue f (c z) := by
  classical
  let E := D - Finsupp.single P₀ (m : ℤ)
  let t (v : Place K F) := if v = P₀ then x ^ (-(m : ℤ)) else 1
  let a (v : Place K F) := if v = P₀ then c₀ else c v
  have nz : x ≠ 0 := by
    intro zero
    rw [zero, Place.ord_zero] at hx
    omega
  have order (v) (h : v ∈ insert P₀ Z) : t v ≠ 0 ∧ v.ord (t v) = E v := by
    unfold t E
    rw [sub_apply]
    by_cases eq : v = P₀
    · subst v
      rw [ite_eq_left (show P₀ = P₀ from rfl), Finsupp.single_eq_same, hP₀D, Place.ord_zpow, hx,
        mul_one, zero_sub]
      exact ⟨zpow_ne_zero _ nz, rfl⟩
    · rw [ite_eq_right eq, Finsupp.single_eq_of_ne eq, sub_zero,
        hZ v ((Finset.mem_insert.mp h).resolve_left eq)]
      exact ⟨one_ne_zero, v.ord_one⟩
  have size : 2 * (g : ℤ) + (insert P₀ Z).card ≤ E.degree + 1 := by
    unfold E
    rw [Finset.card_insert_of_notMem hP₀Z, map_sub, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
    omega
  obtain ⟨f, hf, values⟩ := weighted_interpolation_of_dimension_formula hRR E
    (insert P₀ Z) t order size a
  refine ⟨f, hf, ?_, fun v hv => ?_⟩
  · simpa only [t, a, ite_true, mul_comm] using values P₀ (Finset.mem_insert_self _ _)
  · have neq : v ≠ P₀ := fun eq => hP₀Z (eq ▸ hv)
    simpa only [t, a, ite_eq_right neq, one_mul] using values v (Finset.mem_insert_of_mem hv)

end AlgebraicCurve.RROpens

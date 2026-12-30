/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Roots

/-! # Cancellation on a cyclic module over a valuation subring -/

public section

open IsLocalRing Polynomial

namespace AlgebraicCurve

private def cancellable {L F : Type*} [Field L] [Field F]
    (S : Subring F) (f : F) (ev : Polynomial L →+* F) : Submonoid (Polynomial L) where
  carrier := {P | ev P ∈ S ∧ ∀ b ∈ S, f * b * ev P ∈ S → f * b ∈ S}
  one_mem' := ⟨by rw [map_one]; exact S.one_mem, fun b _ h => by rwa [map_one, mul_one] at h⟩
  mul_mem' := by
    rintro P Q ⟨hp, left⟩ ⟨hq, right⟩
    rw [Set.mem_ofPred_eq, map_mul]
    refine ⟨S.mul_mem hp hq, fun b hb h => left b hb ?_⟩
    rw [mul_assoc]
    apply right _ (S.mul_mem hb hp)
    rwa [mul_assoc f, mul_assoc b, ← mul_assoc f]

private theorem smallRoot {A : Type*} [CommRing A] [IsLocalRing A]
    {P : Polynomial A} (monic : P.Monic)
    (lower : ∀ i, i < P.natDegree → P.coeff i ∈ maximalIdeal A)
    {a : A} (root : P.eval a = 0) : a ∈ maximalIdeal A := by
  have tail : ∑ i ∈ Finset.range P.natDegree, P.coeff i * a ^ i ∈ maximalIdeal A :=
    Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (lower i (Finset.mem_range.mp hi))
  apply Ideal.IsPrime.mem_of_pow_mem (inferInstance : (maximalIdeal A).IsPrime) P.natDegree
  apply ((maximalIdeal A).add_mem_iff_right tail).mp
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree, one_mul] at root
  rw [root]
  exact (maximalIdeal A).zero_mem

end AlgebraicCurve

open AlgebraicCurve

theorem _root_.AlgebraicCurve.mem_of_mul_eval2_mem_of_forall_coeff_mem_maximalIdeal
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] (S : Subring F)
    (hAS : ∀ a : ↥A, algebraMap L F (a : L) ∈ S) (T : F) (hT : T ∈ S) (f : F)
    (P : Polynomial ↥A) (hP : P.Monic) (hPc : ∀ i : ℕ, i < P.natDegree → P.coeff i ∈ maximalIdeal
      ↥A)
    (hfP : f * Polynomial.eval₂ ((algebraMap L F).comp (algebraMap ↥A L)) T P ∈ S)
    (hc : ∀ c : ↥A, c ∈ maximalIdeal ↥A →
      ∃ O : Subring F, S ≤ O ∧ f ∈ O ∧ ∀ u : F, u ∈ O → u * (T - algebraMap L F (c : L)) ∈ S → u ∈
        S) :
    f ∈ S  := by
  classical
  let Q := P.map (algebraMap (↥A) L)
  let ev := Polynomial.eval₂RingHom (algebraMap L F) T
  have monic : Q.Monic := hP.map _
  have factor : Q ∈ cancellable S f ev := by
    rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq monic
      IsAlgClosed.card_roots_eq_natDegree]
    apply multiset_prod_mem
    intro R hR
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hR
    have zero := ((Polynomial.mem_roots monic.ne_zero).mp hr).eq_zero
    have integral : IsIntegral (↥A) r :=
      ⟨P, hP, by rw [Polynomial.eval₂_eq_eval_map]; exact zero⟩
    obtain ⟨c, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ↥A) (K := L)).mp integral
    have root : P.eval c = 0 := by
      apply IsFractionRing.injective (↥A) L
      rw [map_zero, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map]
      exact zero
    obtain ⟨O, incl, member, cancel⟩ := hc c (smallRoot hP hPc root)
    have value : ev (X - C (algebraMap (↥A) L c)) = T - algebraMap L F (c : L) := by
      change Polynomial.eval₂ (algebraMap L F) T (X - C (algebraMap (↥A) L c)) =
        T - algebraMap L F (algebraMap (↥A) L c)
      rw [eval₂_sub, eval₂_X, eval₂_C]
    refine ⟨value.symm ▸ S.sub_mem hT (hAS c), fun b hb h => ?_⟩
    exact cancel _ (O.mul_mem member (incl hb)) (value ▸ h)
  have original : f * 1 * ev Q ∈ S := by
    rw [mul_one]
    change f * Polynomial.eval₂ (algebraMap L F) T (P.map (algebraMap (↥A) L)) ∈ S
    rwa [Polynomial.eval₂_map]
  simpa only [mul_one] using factor.2 1 S.one_mem original

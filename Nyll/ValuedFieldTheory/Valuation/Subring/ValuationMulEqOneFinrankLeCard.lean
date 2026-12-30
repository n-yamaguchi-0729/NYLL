/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Constant representatives for values at completely split valuations

Lift independent residue data to a basis. Normalizing coefficients gives a
multiple that is integral everywhere and a unit somewhere. To obtain a unit
at a prescribed valuation, first clear the denominator of an algebraic
power ratio simultaneously. This works even when the valuations have a
nontrivial common coarsening.
-/

@[expose] public section

namespace ValuationSubring

section

variable {F E ι σ : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Finite ι] [Fintype σ]

/-- A simultaneous integral normalization can be focused at any chosen valuation. -/
private theorem unit_at_selected (Q : ValuationSubring F) (W : ι → ValuationSubring E)
    (hW : ∀ i, (W i).comap (algebraMap F E) = Q)
    (normalize : ∀ x : E, x ≠ 0 → ∃ a : F,
      (∀ j, algebraMap F E a * x ∈ W j) ∧ ∃ j, (W j).valuation (algebraMap F E a * x) = 1)
    (i : ι) (g : E) (hg : g ≠ 0) :
    ∃ a : F, (W i).valuation (algebraMap F E a * g) = 1 := by
  let := Fintype.ofFinite ι
  let f := algebraMap F E
  obtain ⟨n, hn, c, hc, he⟩ :=
    (W i).exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic (E := F) hg
  let r := g ^ n / f c
  have hc' : f c ≠ 0 := (map_ne_zero f).mpr hc
  have hr : r ∈ W i := by
    apply ((W i).valuation_le_one_iff _).mp
    change (W i).valuation (g ^ n / f c) ≤ 1
    rw [map_div₀, he]
    exact (div_self ((W i).valuation.ne_zero_iff.mpr hc')).le
  obtain ⟨t, ht, htr, hu⟩ := exists_mul_mem_forall W r
  have hti := hu i hr
  have ht0 := (W i).valuation.ne_zero_iff.mp (hti.trans_ne one_ne_zero)
  obtain ⟨a, ha, j, hj⟩ := normalize (g * t) (mul_ne_zero hg ht0)
  have hsmall : r * t ^ n ∈ W j := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hm, pow_succ', ← mul_assoc, mul_comm r t]
    exact (W j).mul_mem _ _ (htr j) (pow_mem (ht j) _)
  have hfactor : (f a * (g * t)) ^ n = f (a ^ n * c) * (r * t ^ n) := by
    unfold r
    rw [mul_pow, mul_pow, map_mul, map_pow, mul_assoc, ← mul_assoc (f c),
      mul_div_cancel₀ _ hc']
  have hlarge : 1 ≤ (W j).valuation (f (a ^ n * c)) := by
    have h := congrArg (W j).valuation hfactor
    rw [map_pow, show (W j).valuation (f a * (g * t)) = 1 from hj, one_pow, map_mul] at h
    exact h.le.trans (mul_le_of_le_one_right' (((W j).valuation_le_one_iff _).mpr hsmall))
  have hi : 1 ≤ (W i).valuation (f (a ^ n * c)) := by
    apply le_of_not_gt
    intro h
    exact hlarge.not_gt ((valuation_algebraMap_lt_one_iff_of_comap_eq (hW j) _).mpr
      ((valuation_algebraMap_lt_one_iff_of_comap_eq (hW i) _).mp h))
  have hle := ((W i).valuation_le_one_iff _).mpr (ha i)
  rw [← mul_assoc, map_mul, hti, mul_one] at hle
  refine ⟨a, le_antisymm hle ?_⟩
  apply (one_le_pow_iff_of_nonneg zero_le hn.ne').mp
  rw [← map_pow, mul_pow, map_mul, he]
  rw [map_mul, map_pow, map_mul] at hi
  exact hi

/-- The matrix of prescribed residues can be rectangular at each valuation.
Together its columns must detect every vector with a unit coefficient. -/
private theorem unit_of_coordinates (Q : ValuationSubring F) (W : ι → ValuationSubring E)
    (hinj : Function.Injective W) (hW : ∀ i, (W i).comap (algebraMap F E) = Q)
    (u : σ → ι → E) (hu : ∀ s j, u s j ∈ W j)
    (detect : ∀ a : σ → F, (∀ s, a s ∈ Q) → (∃ s, Q.valuation (a s) = 1) →
      ∃ j, (W j).valuation (∑ s, algebraMap F E (a s) * u s j) = 1)
    (size : Module.finrank F E ≤ Fintype.card σ)
    (i : ι) (g : E) (hg : g ≠ 0) :
    ∃ a : F, (W i).valuation (algebraMap F E a * g) = 1 := by
  classical
  let := Fintype.ofFinite ι
  have inc (i j : ι) (h : W i ≤ W j) : i = j :=
    hinj (eq_of_le_of_comap_eq h ((hW i).trans (hW j).symm))
  choose z hz using fun s ↦ exists_forall_mem_and_sub_mem_nonunits W inc (u s) (hu s)
  have scale (b : σ → F) (hb : b ≠ 0) :
      ∃ a : F, (∀ j, algebraMap F E a * (∑ s, b s • z s) ∈ W j) ∧
        ∃ j, (W j).valuation (algebraMap F E a * (∑ s, b s • z s)) = 1 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hb
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun s ↦ Q.valuation (b s)) ⟨l, Finset.mem_univ l⟩
    have hk0 := (Q.valuation.pos_iff.mpr (show b l ≠ 0 from hl)).trans_le
      (hk l (Finset.mem_univ l))
    let a (s) := (b k)⁻¹ * b s
    have ha (s) : a s ∈ Q := by
      apply (Q.valuation_le_one_iff _).mp
      unfold a
      rw [map_mul, map_inv₀]
      exact (mul_le_mul_of_nonneg_left (hk s (Finset.mem_univ s)) zero_le).trans_eq
        (inv_mul_cancel₀ hk0.ne')
    have hak : Q.valuation (a k) = 1 := by
      unfold a
      rw [inv_mul_cancel₀ (Q.valuation.pos_iff.mp hk0), map_one]
    obtain ⟨j, hj⟩ := detect a ha ⟨k, hak⟩
    refine ⟨(b k)⁻¹, ?_⟩
    rw [show algebraMap F E (b k)⁻¹ * (∑ s, b s • z s) =
      ∑ s, algebraMap F E (a s) * z s by
        simp only [a, Algebra.smul_def, Finset.mul_sum, map_mul, mul_assoc]]
    refine ⟨fun l ↦ sum_mem fun s _ ↦ (W l).mul_mem _ _
      ((algebraMap_mem_iff_of_comap_eq (hW l) _).mpr (ha s)) (hz s l).1, j, ?_⟩
    exact valuation_sum_algebraMap_mul_eq_one_of_sub (hW j) Finset.univ a ha
      (fun s ↦ u s j) z (fun s _ _ ↦ (W j).mem_nonunits_iff.mp (hz s j).2) hj
  have li : LinearIndependent F z := by
    apply Fintype.linearIndependent_iff.mpr
    intro b h s
    by_cases hb : b = 0
    · rw [hb, Pi.zero_apply]
    obtain ⟨a, _, j, hj⟩ := scale b hb
    rw [h, mul_zero, map_zero] at hj
    exact (zero_ne_one hj).elim
  refine unit_at_selected Q W hW ?_ i g hg
  intro x hx
  have : Nonempty σ := Fintype.card_pos_iff.mp (Module.finrank_pos.trans_le size)
  have hspan := li.span_eq_top_of_card_eq_finrank (le_antisymm li.fintype_card_le_finrank size)
  have hm : x ∈ Submodule.span F (Set.range z) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  rw [← hb]
  apply scale
  intro h
  apply hx
  rw [← hb, h]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]

end

theorem exists_valuation_mul_eq_one_of_finrank_le_card
    {F F' : Type*} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']
    (O : ValuationSubring F) {ι : Type*} [Fintype ι] (O' : ι → ValuationSubring F')
    (hinj : Function.Injective O') (hO' : ∀ i, (O' i).comap (algebraMap F F') = O)
    (hcard : Module.finrank F F' ≤ Fintype.card ι) (i : ι) (g : F') (hg : g ≠ 0) :
    ∃ h : F, (O' i).valuation (algebraMap F F' h * g) = 1 := by
  classical
  let u (s j : ι) := if s = j then (1 : F') else 0
  refine unit_of_coordinates O O' hinj hO' u ?_ ?_ hcard i g hg
  · intro s j
    unfold u
    split
    · exact one_mem _
    · exact zero_mem _
  · rintro a _ ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [u, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact (valuation_algebraMap_eq_one_iff_of_comap_eq (hO' k) _).mpr hk

theorem exists_valuation_mul_eq_one_of_forall_sup_eq_top
    {F F' : Type*} [Field F] [Field F'] [Algebra F F'] [FiniteDimensional F F']
    (Q : ValuationSubring F) (S : Finset (ValuationSubring F'))
    (hS : ∀ P ∈ S, P.comap (algebraMap F F') = Q)
    {σ : Type*} [Fintype σ] (cls : σ → ValuationSubring F') (hcls : ∀ s, cls s ∈ S)
    (ω : σ → F') (hω : ∀ s, ω s ∈ cls s)
    (hind : ∀ P ∈ S, ∀ a : σ → F, (∀ s, a s ∈ Q) → (∀ s, cls s ≠ P → a s = 0) →
      (∃ s, Q.valuation (a s) = 1) → P.valuation (∑ s, algebraMap F F' (a s) * ω s) = 1)
    (hcard : Module.finrank F F' ≤ Fintype.card σ)
    (P₀ : ValuationSubring F') (hP₀ : P₀ ∈ S) (_hindep : ∀ P ∈ S, P ≠ P₀ → P₀ ⊔ P = ⊤)
    (g : F') (hg : g ≠ 0) :
    ∃ h : F, P₀.valuation (algebraMap F F' h * g) = 1 := by
  classical
  let W (j : S) := j.val
  let u (s : σ) (j : S) := if cls s = W j then ω s else 0
  refine unit_of_coordinates Q W Subtype.val_injective (fun j ↦ hS _ j.property)
    u ?_ ?_ hcard ⟨P₀, hP₀⟩ g hg
  · intro s j
    unfold u
    split
    · rename_i he
      rw [← he]
      exact hω s
    · exact zero_mem _
  · rintro a ha ⟨k, hk⟩
    let b (s) := if cls s = cls k then a s else 0
    have hb (s) : b s ∈ Q := by
      unfold b
      split
      · exact ha s
      · exact zero_mem _
    have h := hind _ (hcls k) b hb (fun s hs ↦ ite_eq_right hs)
      ⟨k, by simpa only [b, ite_eq_left rfl] using hk⟩
    refine ⟨⟨cls k, hcls k⟩, ?_⟩
    simpa only [b, u, W, apply_ite (algebraMap F F'), map_zero, ite_mul, mul_ite,
      zero_mul, mul_zero] using h

end ValuationSubring

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay

/-!
# Counting monomials by a coordinate slice

Choose a variable occurring in the lower level. Monomials avoiding it
form a smaller problem at the same degree. Those containing it give a
problem of lower degree after cancelling the variable. The latter upper
level also injects directly into the entire original lower level.
-/

@[expose] public section

namespace Finsupp

variable {σ : Type*} [DecidableEq σ]

private def divisible (i : σ) (X : Finset (σ →₀ ℕ)) :=
  X.filter (fun u => 1 ≤ u i)

private def avoiding (i : σ) (X : Finset (σ →₀ ℕ)) :=
  X.filter (fun u => ¬1 ≤ u i)

private noncomputable def reduced (i : σ) (X : Finset (σ →₀ ℕ)) :=
  (divisible i X).image (fun u => u - single i 1)

private theorem split_size (i : σ) (X : Finset (σ →₀ ℕ)) :
    (avoiding i X).card + (reduced i X).card = X.card := by
  have inj : Set.InjOn (fun u : σ →₀ ℕ => u - single i 1) ↑(divisible i X) := by
    intro u hu v hv eq
    have up : 1 ≤ u i := (Finset.mem_filter.mp hu).2
    have vp : 1 ≤ v i := (Finset.mem_filter.mp hv).2
    calc
      u = u - single i 1 + single i 1 := (sub_add_single_one_cancel (by omega)).symm
      _ = v - single i 1 + single i 1 := congrArg (· + single i 1) eq
      _ = v := sub_add_single_one_cancel (by omega)
  rw [reduced, Finset.card_image_of_injOn inj, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := X) (p := fun u => 1 ≤ u i)

private theorem reduced_degree (i : σ) {X : Finset (σ →₀ ℕ)} {d : ℕ}
    (hX : ∀ u ∈ X, u.degree = d + 1) : ∀ v ∈ reduced i X, v.degree = d := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨mem, pos⟩ := Finset.mem_filter.mp hu
  have sum := congrArg degree (sub_add_single_one_cancel (u := u) (i := i) (by omega))
  rw [map_add, degree_single, hX u mem] at sum
  exact Nat.add_right_cancel sum

private def Shadow (B C : Finset (σ →₀ ℕ)) : Prop :=
  ∀ u ∈ C, ∀ i, 1 ≤ u i → u - single i 1 ∈ B

private theorem reduced_shadow {B C : Finset (σ →₀ ℕ)} (h : Shadow B C) (i : σ) :
    Shadow (reduced i B) (reduced i C) := by
  intro v hv j pos
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨mem, up⟩ := Finset.mem_filter.mp hu
  rw [tsub_apply] at pos
  refine Finset.mem_image.mpr ⟨u - single j 1, Finset.mem_filter.mpr
    ⟨h u mem j (by omega), ?_⟩, ?_⟩
  · rw [tsub_apply]
    by_cases eq : i = j
    · subst j
      exact pos
    · rw [single_eq_of_ne eq]
      omega
  · apply Finsupp.ext
    intro k
    simp only [tsub_apply]
    omega

omit [DecidableEq σ] in
private theorem has_variable (u : σ →₀ ℕ) (pos : 0 < u.degree) : ∃ i, 1 ≤ u i := by
  by_contra none
  have eq : u = 0 := by
    apply Finsupp.ext
    intro i
    have h : ¬1 ≤ u i := fun hi => none ⟨i, hi⟩
    rw [zero_apply]
    omega
  rw [eq, map_zero] at pos
  exact (Nat.lt_irrefl _) pos

omit [DecidableEq σ] in
private theorem count_shadow (k : ℕ) :
    ∀ d : ℕ, 1 ≤ d → ∀ B C : Finset (σ →₀ ℕ), d + B.card ≤ k →
      (∀ m ∈ B, m.degree = d) → (∀ u ∈ C, u.degree = d + 1) → Shadow B C →
      C.card ≤ Nat.macaulayPow d B.card := by
  classical
  induction k with
  | zero =>
    intro d hd B C budget
    omega
  | succ k ih =>
    intro d hd B C budget hB hC h
    by_cases nonempty : B.Nonempty
    · obtain ⟨m, hm⟩ := nonempty
      obtain ⟨i, hi⟩ := has_variable m (by rw [hB m hm]; exact hd)
      have split := split_size i B
      have pos : 0 < (reduced i B).card := Finset.card_pos.mpr
        ⟨m - single i 1, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hi⟩, rfl⟩⟩
      have left := ih d hd (avoiding i B) (avoiding i C) (by omega)
        (fun u hu => hB u (Finset.mem_filter.mp hu).1)
        (fun u hu => hC u (Finset.mem_filter.mp hu).1) (by
          intro u hu j hj
          obtain ⟨mem, avoid⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨h u mem j hj, by rw [tsub_apply]; omega⟩)
      have sub : reduced i C ⊆ B := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨mem, up⟩ := Finset.mem_filter.mp hu
        exact h u mem i up
      have cap := Finset.card_le_card sub
      rw [← split] at cap ⊢
      rw [← split_size i C]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      cases e with
      | zero =>
        exact (Nat.add_le_add left cap).trans (Nat.Macaulay.slice_one _ _ pos)
      | succ e =>
        have right := ih (e + 1) (Nat.succ_pos e) (reduced i B) (reduced i C)
          (by omega) (reduced_degree i hB) (reduced_degree i hC) (reduced_shadow h i)
        exact (Nat.add_le_add left (le_min cap right)).trans (Nat.Macaulay.slice_step _ _ _)
    · have empty : C = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro u hu
        obtain ⟨i, hi⟩ := has_variable u (by rw [hC u hu]; omega)
        exact nonempty ⟨_, h u hu i hi⟩
      rw [empty, Finset.card_empty]
      exact Nat.zero_le _

theorem card_le_macaulayPow_card_of_forall_sub_single_mem
    (n d : ℕ) (hd : 1 ≤ d) (B : Finset (Fin (n + 1) →₀ ℕ)) (hB : ∀ m ∈ B, m.degree = d)
    (C : Finset (Fin (n + 1) →₀ ℕ)) (hC : ∀ u ∈ C, u.degree = d + 1)
    (hCB : ∀ u ∈ C, ∀ i : Fin (n + 1), 1 ≤ u i → u - Finsupp.single i 1 ∈ B) :
    C.card ≤ Nat.macaulayPow d B.card :=
  count_shadow (d + B.card) d hd B C le_rfl hB hC hCB

end Finsupp

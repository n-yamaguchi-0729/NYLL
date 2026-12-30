/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Next

/-!
# Induction in the unbounded vertical direction

The choice up to each vertical degree can be extended without changing
earlier degrees. Taking the eventual values gives all the desired opens,
with prescribed compact sets at the vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.BoundedRefinement

variable {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X} {N : ℕ}
  {V W : Family U N} {n : ℕ} {B : Sets U n N}

theorem boundaries_congr (he : ∀ m, m < n → V m = W m) (s : Degree N) :
    boundaries V n s = boundaries W n s := by
  unfold boundaries
  exact congrArg ((U.row (idx s)).prior n trivial).matchingRegion
    (funext fun m => funext fun hm => congrFun (he m hm) s)

theorem Valid.of_agree (h : Valid V n) (he : ∀ m, m < n → W m = V m) :
    Valid W n where
  compact m hm := by rw [he m hm]; exact h.compact m hm
  opened m hm := by rw [he m hm]; exact h.opened m hm
  horizontal m hm := by rw [he m hm]; exact h.horizontal m hm
  vertical {m k} hm hk := by rw [he m hm, he k hk]; exact h.vertical hm hk
  covers m hm s := by
    rw [he m hm, boundaries_congr (V := W) (W := V)
      (fun i hi => he i (hi.trans hm)) s]
    exact h.covers m hm s

theorem Valid.extend (h : Valid V n) (b : Next V n B)
    (he : ∀ m, m < n → W m = V m) (ht : W n = B) :
    Valid W (n + 1) where
  compact m hm := by
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with hl | rfl
    · rw [he m hl]
      exact h.compact m hl
    · rw [ht]
      exact b.compact
  opened m hm := by
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with hl | rfl
    · rw [he m hl]
      exact h.opened m hl
    · rw [ht]
      exact b.opened
  horizontal m hm := by
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with hl | rfl
    · rw [he m hl]
      exact h.horizontal m hl
    · rw [ht]
      exact b.horizontal
  vertical {m k} hm hk := by
    rcases (Nat.le_of_lt_succ hm).lt_or_eq with hl | rfl
    · rw [he m hl]
      rcases (Nat.le_of_lt_succ hk).lt_or_eq with hj | rfl
      · rw [he k hj]
        exact h.vertical hl hj
      · rw [ht]
        exact fun s a _ hx => mem_allowed.mp (b.inside s hx) m hl a
    · rw [ht]
      rcases (Nat.le_of_lt_succ hk).lt_or_eq with hj | rfl
      · rw [he k hj]
        exact b.up hj
      · rw [ht]
        exact b.self
  covers m hm s := by
    have hl := Nat.le_of_lt_succ hm
    rw [boundaries_congr (V := W) (W := V) (fun i hi => he i (hi.trans_le hl)) s]
    rcases hl.lt_or_eq with hj | rfl
    · rw [he m hj]
      exact h.covers m hj s
    · rw [ht]
      exact b.covers s

theorem Valid.exists_extension (h : Valid V n) (hb : NoetherianLevels X)
    (seed : Sets U n N) (hc : ∀ s, IsCompact (seed s))
    (hs : ∀ s, seed s ⊆ allowed V n s) :
    ∃ W : Family U N, Valid W (n + 1) ∧ (∀ m, m < n → W m = V m) ∧
      ∀ s, seed s ⊆ W n s := by
  obtain ⟨B, hn, ha⟩ := h.exists_next hb seed hc hs
  let W := Function.update V n B
  have he : ∀ m, m < n → W m = V m := fun _ hm => Function.update_of_ne hm.ne _ _
  have ht : W n = B := Function.update_self _ _ _
  exact ⟨W, h.extend hn he ht, he, ht.symm ▸ ha⟩

theorem valid_zero (V : Family U N) : Valid V 0 where
  compact _ hm := (Nat.not_lt_zero _ hm).elim
  opened _ hm := (Nat.not_lt_zero _ hm).elim
  horizontal _ hm := (Nat.not_lt_zero _ hm).elim
  vertical hm := (Nat.not_lt_zero _ hm).elim
  covers _ hm := (Nat.not_lt_zero _ hm).elim

/-- Simultaneous quasi-compact opens in the full vertical range. -/
theorem exists_family (hb : NoetherianLevels X) (seed : Sets U 0 N)
    (hc : ∀ s, IsCompact (seed s)) :
    ∃ V : Family U N, (∀ n, Valid V n) ∧ ∀ s, seed s ⊆ V 0 s := by
  obtain ⟨V, hV, _, hv⟩ :=
    (valid_zero (U := U) (N := N) (fun _ _ => ∅)).exists_extension hb seed hc
      (fun _ _ _ => mem_allowed.mpr fun _ hm => (Nat.not_lt_zero _ hm).elim)
  let Stage (n : ℕ) := {W : Family U N // Valid W (n + 1)}
  have ext (n : ℕ) (W : Stage n) :
      ∃ Z : Stage (n + 1), ∀ m, m ≤ n → Z.val m = W.val m := by
    obtain ⟨Z, hz, he, _⟩ := W.property.exists_extension hb (fun _ => ∅)
      (fun _ => isCompact_empty) (fun _ => Set.empty_subset _)
    exact ⟨⟨Z, hz⟩, fun m hm => he m (Nat.lt_succ_of_le hm)⟩
  let T : ∀ n, Stage n := Nat.rec ⟨V, hV⟩ fun n W => (ext n W).choose
  have agree (m n : ℕ) (h : m ≤ n) : (T n).val m = (T m).val m := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ k h ih => exact ((ext k (T k)).choose_spec m h).trans ih
  let W : Family U N := fun m => (T m).val m
  refine ⟨W, ?_, hv⟩
  intro n
  cases n with
  | zero => exact valid_zero _
  | succ n =>
    exact (T n).property.of_agree fun m hm => (agree m n (Nat.le_of_lt_succ hm)).symm

end EtaleHomotopy.BoundedRefinement

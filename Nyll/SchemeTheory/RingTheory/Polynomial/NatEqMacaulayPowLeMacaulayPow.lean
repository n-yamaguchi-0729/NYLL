/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.PiLex
public import Mathlib.Data.DFinsupp.WellFounded
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay

/-!
# Stabilization of sequences bounded by Macaulay growth

Read the binomial expansion as a partition. A maximal growth step preserves
the partition, and a strict step decreases it lexicographically. Transposing
the partition gives a finite vector once its largest part is bounded.
-/

@[expose] public section

section ProofImplementation

open _root_.Nat.Macaulay

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Nat_exists_forall_eq_macaulayPow_of_forall_le_macaulayPow

namespace GotzNum

/-- Row lengths of the partition associated to the degree-`d` expansion of `a`. -/
def vec : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ _ => 0
  | d + 1 => fun a p => match p with
    | 0 => top d a - d
    | i + 1 => vec d (rem d a) i

@[scoped simp] theorem vec_zero (a p : ℕ) : vec 0 a p = 0 := rfl
@[scoped simp] theorem vec_succ_zero (d a : ℕ) : vec (d + 1) a 0 = top d a - d := rfl
@[scoped simp] theorem vec_succ_succ (d a p : ℕ) : vec (d + 1) a (p + 1) = vec d (rem d a) p := rfl

theorem vec_eq_zero_of_le : ∀ (d a p : ℕ), d ≤ p → vec d a p = 0 := by
  intro d a p
  induction p generalizing d a with
  | zero =>
    intro le
    rw [Nat.eq_zero_of_le_zero le, vec_zero]
  | succ i ih =>
    cases d with
    | zero => exact fun _ => rfl
    | succ k => exact fun le => ih k (rem k a) (Nat.le_of_succ_le_succ le)

theorem vec_macaulayPow : ∀ (d a : ℕ), vec (d + 1) (Nat.macaulayPow d a) = vec d a := by
  intro d a
  funext p
  induction p generalizing d a with
  | zero =>
    cases d with
    | zero => rw [vec_succ_zero, macaulayPow_zero, top_zero_right, Nat.sub_self, vec_zero]
    | succ d =>
      rw [vec_succ_zero, top_macaulayPow, vec_succ_zero]
      omega
  | succ i ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [vec_succ_succ, rem_macaulayPow]
      exact ih d (rem d a)

theorem vec_succ_le : ∀ (d a p : ℕ), vec d a (p + 1) ≤ vec d a p := by
  intro d a p
  induction p generalizing d a with
  | zero =>
    cases d with
    | zero => exact le_rfl
    | succ d =>
      cases d with
      | zero => exact Nat.zero_le _
      | succ d =>
        change top d (rem (d + 1) a) - d ≤ top (d + 1) a - (d + 1)
        have bound := top_lt_of_lt_choose d _ _ (rem_lt (d + 1) a)
        omega
  | succ i ih =>
    cases d with
    | zero => exact le_rfl
    | succ d => exact ih d (rem d a)

theorem vec_antitone (d a : ℕ) : Antitone (vec d a) :=
  antitone_nat_of_succ_le fun p => vec_succ_le d a p

private theorem leading {d a b : ℕ} (h : a < b) (same : top d a = top d b) :
    rem d a < rem d b := by
  have right := rem_add_choose d b
  rw [← same] at right
  have left := rem_add_choose d a
  omega

theorem lex_vec_of_lt : ∀ (d : ℕ) {a b : ℕ}, a < b →
    Pi.Lex (· < ·) (fun {_} => (· < ·)) (vec (d + 1) a) (vec (d + 1) b) := by
  intro d
  induction d with
  | zero =>
    intro a b h
    refine ⟨0, fun j hj => (Nat.not_lt_zero _ hj).elim, ?_⟩
    rw [vec_succ_zero, vec_succ_zero, top_zero_left, top_zero_left, Nat.sub_zero, Nat.sub_zero]
    exact h
  | succ d ih =>
    intro a b h
    rcases (top_mono (d + 1) h.le).eq_or_lt with eq | lt
    · obtain ⟨i, before, atIndex⟩ := ih (leading h eq)
      refine ⟨i + 1, ?_, atIndex⟩
      intro j hj
      cases j with
      | zero => exact congrArg (· - (d + 1)) eq
      | succ j => exact before j (Nat.lt_of_succ_lt_succ hj)
    · refine ⟨0, fun j hj => (Nat.not_lt_zero _ hj).elim, ?_⟩
      rw [vec_succ_zero, vec_succ_zero]
      have := d_le_top (d + 1) a
      omega

theorem not_lex_self (x : ℕ → ℕ) : ¬ Pi.Lex (· < ·) (fun {_} => (· < ·)) x x :=
  fun ⟨_, _, bad⟩ => (lt_irrefl _) bad

theorem vec_injective (d : ℕ) {a b : ℕ} (h : vec (d + 1) a = vec (d + 1) b) : a = b := by
  have bound {m n : ℕ} (same : vec (d + 1) m = vec (d + 1) n) : n ≤ m := by
    exact le_of_not_gt fun lt => by
      have hlt := lex_vec_of_lt d lt
      rw [same] at hlt
      exact not_lex_self _ hlt
  exact le_antisymm (bound h.symm) (bound h)

theorem eq_or_lex_of_le (d : ℕ) {a b : ℕ} (h : a ≤ b) :
    vec (d + 1) a = vec (d + 1) b ∨
      Pi.Lex (· < ·) (fun {_} => (· < ·)) (vec (d + 1) a) (vec (d + 1) b) := by
  exact h.eq_or_lt.imp (congrArg (vec (d + 1))) (lex_vec_of_lt d)

theorem head_le_of_eq_or_lex {x y : ℕ → ℕ}
    (h : x = y ∨ Pi.Lex (· < ·) (fun {_} => (· < ·)) x y) : x 0 ≤ y 0 := by
  rcases h with rfl | ⟨p, before, lt⟩
  · exact le_rfl
  rcases Nat.eq_zero_or_pos p with rfl | pos
  · exact lt.le
  · exact (before 0 pos).le

/-- First row falling strictly below a given column. -/
noncomputable def cnt (t : ℕ) (x : ℕ → ℕ) : ℕ := sInf {p | x p < t}

theorem cnt_eq (t : ℕ) (x : ℕ → ℕ) (h : ∃ p, x p < t) : cnt t x = Nat.find h :=
  le_antisymm (Nat.sInf_le (s := {p | x p < t}) (m := Nat.find h) (Nat.find_spec h))
    (Nat.find_min' h (Nat.sInf_mem (s := {p | x p < t}) h))

/-- Column lengths in decreasing order of column index. -/
noncomputable def cv (M : ℕ) (x : ℕ → ℕ) : Fin M → ℕ :=
  fun i => cnt (M - i.val) x

private theorem earlier {p t : ℕ} {x y : ℕ → ℕ} (agree : ∀ i < p, x i = y i)
    (hx : x p < t) (hy : y p < t) : cnt t x ≤ cnt t y := by
  have hy' : y (cnt t y) < t := Nat.sInf_mem (s := {i | y i < t}) ⟨p, hy⟩
  rcases lt_or_ge (cnt t y) p with lt | le
  · exact Nat.sInf_le (s := {i | x i < t}) (by
      change x (cnt t y) < t
      rw [agree _ lt]
      exact hy')
  · exact (Nat.sInf_le (s := {i | x i < t}) (m := p) hx).trans le

theorem cv_lex {M : ℕ} {x y : ℕ → ℕ} (hy : Antitone y) (hyM : y 0 ≤ M) (hy0 : ∃ q, y q = 0)
    (h : Pi.Lex (· < ·) (fun {_} => (· < ·)) x y) :
    Pi.Lex (· < ·) (fun {_} => (· < ·)) (cv M x) (cv M y) := by
  obtain ⟨p, before, drop⟩ := h
  have upper := (hy (Nat.zero_le p)).trans hyM
  refine ⟨⟨M - y p, by omega⟩, ?_, ?_⟩
  · intro j hj
    change j.val < M - y p at hj
    have strict : y p < M - j.val := by omega
    exact le_antisymm (earlier before (drop.trans strict) strict)
      (earlier (fun i hi => (before i hi).symm) strict (drop.trans strict))
  · change cnt (M - (M - y p)) x < cnt (M - (M - y p)) y
    rw [Nat.sub_sub_self upper]
    obtain ⟨q, hq⟩ := hy0
    have hits : y (cnt (y p) y) < y p :=
      Nat.sInf_mem (s := {i | y i < y p}) ⟨q, by change y q < y p; omega⟩
    exact lt_of_le_of_lt (Nat.sInf_le (s := {i | x i < y p}) (m := p) drop)
      (lt_of_not_ge fun le => hits.not_ge (hy le))

theorem eventually_eq (H : ℕ → ℕ) (d₀ : ℕ)
    (hH : ∀ d, d₀ ≤ d → H (d + 1) ≤ Nat.macaulayPow d (H d)) :
    ∃ D₀ : ℕ, ∀ e, D₀ ≤ e → H (e + 1) = Nat.macaulayPow e (H e) := by
  classical
  let row := fun i => vec i (H i)
  let M := row d₀ 0
  have decrease (d) (hd : d₀ ≤ d) :
      row (d + 1) = row d ∨ Pi.Lex (· < ·) (fun {_} => (· < ·)) (row (d + 1)) (row d) := by
    have step := eq_or_lex_of_le d (hH d hd)
    rw [vec_macaulayPow] at step
    exact step
  have width (i) (hi : d₀ ≤ i) : row i 0 ≤ M := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (head_le_of_eq_or_lex (decrease i hi)).trans ih
  let weight := fun i => cv M (row i)
  have wf : WellFounded (Pi.Lex (· < ·) (fun {_ : Fin M} => ((· < ·) : ℕ → ℕ → Prop))) :=
    Pi.Lex.wellFounded (· < ·)
  let bad := {d : ℕ | d₀ ≤ d ∧ H (d + 1) ≠ Nat.macaulayPow d (H d)}
  by_contra no
  have later (i : ℕ) (hi : d₀ ≤ i) : ∃ j, i ≤ j ∧ j ∈ bad := by
    by_contra none
    exact no ⟨i, fun j hj => by
      by_contra diff
      exact none ⟨j, hj, hi.trans hj, diff⟩⟩
  obtain ⟨i, _, ibad⟩ := later d₀ le_rfl
  obtain ⟨_, ⟨j, jbad, rfl⟩, minimal⟩ :=
    wf.has_min (weight '' bad) ⟨_, i, ibad, rfl⟩
  have strict := lex_vec_of_lt j (lt_of_le_of_ne (hH j jbad.1) jbad.2)
  rw [vec_macaulayPow] at strict
  have small := cv_lex (M := M) (vec_antitone _ _) (width j jbad.1)
    ⟨j, vec_eq_zero_of_le j _ _ le_rfl⟩ strict
  have next := later (j + 1) (Nat.le_succ_of_le jbad.1)
  let k := Nat.find next
  have spec : j + 1 ≤ k ∧ k ∈ bad := Nat.find_spec next
  have fixed : ∀ r, j + 1 ≤ r → r ≤ k → row r = row (j + 1) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ r hr ih =>
      intro le
      have eq : H (r + 1) = Nat.macaulayPow r (H r) := by
        by_contra diff
        exact Nat.find_min next le ⟨hr, (Nat.le_succ_of_le jbad.1).trans hr, diff⟩
      change vec (r + 1) (H (r + 1)) = _
      rw [eq, vec_macaulayPow]
      exact ih (Nat.le_of_succ_le le)
  exact minimal _ ⟨k, spec.2, congrArg (cv M) (fixed k spec.1 le_rfl)⟩ small

end GotzNum

open GotzNum in
theorem _root_.Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow
    (H : ℕ → ℕ) (d₀ : ℕ) (_hd₀ : 1 ≤ d₀)
    (hH : ∀ d, d₀ ≤ d → H (d + 1) ≤ Nat.macaulayPow d (H d)) :
    ∃ D₀ : ℕ, ∀ e, D₀ ≤ e → H (e + 1) = Nat.macaulayPow e (H e) :=
  eventually_eq H d₀ hH
end Nat_exists_forall_eq_macaulayPow_of_forall_le_macaulayPow
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation

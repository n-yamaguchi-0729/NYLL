/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.Multisection.BoundedPowers

/-!
# Coefficients for the degree filtration

If `b` and `t` are integral over `R[x]`, choose finitely many module generators of
`R[x,b,t]` including `1,b,t`. Their pairwise products have a common bound on the
degree in `x`. No linear independence is needed.
-/

@[expose] public section

open Submodule
open scoped Pointwise

namespace Algebra.EtaleMultisection

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable {x b t : B} {V : Submodule R B}

/-- All bounded pieces remain in the initial algebra. -/
lemma piece_le {S : Subalgebra R B} (hx : x ∈ S) (hV : V ≤ S.toSubmodule) (n : ℕ) :
    piece x V n ≤ S.toSubmodule := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [piece]
    refine sup_le hV ?_
    intro z hz
    obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists ..).mp hz
    exact S.mul_mem hx (ih hv)

/-- Multiplication by an element of `R[x]` preserves the union of the pieces. -/
private lemma smul_mem_union (a : adjoin R {x}) {v : B} (hv : v ∈ ⨆ n, piece x V n) :
    a • v ∈ ⨆ n, piece x V n := by
  change (a : B) * v ∈ ⨆ n, piece x V n
  have ha : (a : B) ∈ (adjoin R {x}).toSubmodule := a.property
  rw [adjoin_eq_span, ← Submonoid.powers_eq_closure] at ha
  generalize (a : B) = y at ha ⊢
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    obtain ⟨n, hn⟩ := (mem_iSup_of_directed _ (piece_mono x V).directed_le).mp hv
    exact le_iSup (piece x V) (k + n) (shift_mem_piece hn k)
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul _ _ _ hv => rw [smul_mul_assoc]; exact smul_mem _ _ hv

/-- The finite coefficients generate exactly the union of their bounded pieces. -/
private lemma span_le_union (x : B) (V : Submodule R B) :
    (span (adjoin R {x}) (V : Set B)).restrictScalars R ≤ ⨆ n, piece x V n := by
  intro z hz
  rw [restrictScalars_mem] at hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact le_iSup (piece x V) 1 (by rw [piece_one]; exact hz)
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul a _ _ hv => exact smul_mem_union a hv

/-- Find a finite collection of coefficients, with a uniform multiplication bound.
They can be taken in any ground algebra `S` containing the three elements. -/
lemma exists_generators {S : Subalgebra R B} (hx : x ∈ S) (ht : t ∈ S) (hb : b ∈ S)
    (hit : IsIntegral (adjoin R {x}) t) (hib : IsIntegral (adjoin R {x}) b) :
    ∃ (V : Submodule R B) (d : ℕ), V.FG ∧ (1 : B) ∈ V ∧ t ∈ V ∧ b ∈ V ∧
      V ≤ S.toSubmodule ∧ V * V ≤ piece x V d := by
  classical
  let A := adjoin R {x}
  let E := adjoin A ({t, b} : Set B)
  have hE : E.toSubmodule.FG := by
    apply fg_adjoin_of_finite ((Set.finite_singleton b).insert t)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl)
    · exact hit
    · exact hib
  obtain ⟨s, hs, he⟩ := fg_def.mp hE
  have htE : t ∈ E := subset_adjoin (Set.mem_insert _ _)
  have hbE : b ∈ E := subset_adjoin (Set.mem_insert_of_mem _ rfl)
  let V := span R (insert 1 (insert t (insert b s)))
  have hv : V.FG := fg_span (((hs.insert _).insert _).insert _)
  have hVE : V ≤ E.toSubmodule.restrictScalars R := by
    rw [span_le]
    rintro z (rfl | rfl | rfl | hz)
    · exact E.one_mem
    · exact htE
    · exact hbE
    · change z ∈ E.toSubmodule
      rw [← he]
      exact subset_span hz
  have hES : E.toSubmodule.restrictScalars R ≤ S.toSubmodule := by
    have hAS : A ≤ S := adjoin_le (Set.singleton_subset_iff.mpr hx)
    intro z hz
    change z ∈ E at hz
    change z ∈ S
    induction hz using adjoin_induction with
    | mem z hz =>
      rcases hz with (rfl | rfl)
      · exact ht
      · exact hb
    | algebraMap a => exact hAS a.property
    | add _ _ _ _ h h' => exact S.add_mem h h'
    | mul _ _ _ _ h h' => exact S.mul_mem h h'
  have hmul : V * V ≤ E.toSubmodule.restrictScalars R :=
    mul_le.mpr fun _ ha _ hb => E.mul_mem (hVE ha) (hVE hb)
  have hEU : E.toSubmodule.restrictScalars R ≤ ⨆ n, piece x V n := by
    rw [← he]
    refine le_trans (restrictScalars_mono R (span_mono ?_)) (span_le_union x V)
    intro z hz
    exact subset_span (Or.inr (Or.inr (Or.inr hz)))
  obtain ⟨d, hd⟩ := exists_le_stage (hv.mul hv) (piece_mono x V) (hmul.trans hEU)
  exact ⟨V, d, hv, subset_span (Or.inl rfl), subset_span (Or.inr (Or.inl rfl)),
    subset_span (Or.inr (Or.inr (Or.inl rfl))), hVE.trans hES, hd⟩

end Algebra.EtaleMultisection

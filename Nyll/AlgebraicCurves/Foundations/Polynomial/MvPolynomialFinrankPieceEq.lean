/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialRelationMemSpanHomogeneousMemSpan
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomialSubspace
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccEqMacaulayPow
import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomials

/-! # A maximal Hilbert function is determined by its initial two values -/

@[expose] public section

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open AlgebraicCurves.Foundations.Polynomial.Proofs
open MacaulaySuccessorNonvanishing.GotzRegW2 (homogeneous_of_gen)

universe u

theorem MvPolynomial.finrank_piece_eq_of_maximal_growth
    (n m : ℕ) (h : ℕ → ℕ)
    (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
    (h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = h e ∧ Module.finrank K (piece J (e + 1)) = h (e + 1))
    (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hm : Module.finrank K (piece J m) = h m) (hm₁ : Module.finrank K (piece J (m + 1)) = h (m +
      1)) :
    ∀ e, m ≤ e → Module.finrank K (piece J e) = h e := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · by_cases vanish : h 0 = 0
    · rintro e -
      suffices Module.finrank K (piece J e) = 0 ∧ h e = 0 from this.1.trans this.2.symm
      induction e with
      | zero => exact ⟨hm.trans vanish, vanish⟩
      | succ d ih =>
        obtain ⟨L, _, I, _, atD, atSucc⟩ := h₃ d (Nat.zero_le d)
        exact ⟨finrank_piece_succ_eq_zero ih.1,
          atSucc.symm.trans (finrank_piece_succ_eq_zero (atD.trans ih.2))⟩
    have empty := eq_bot_of_nonzero_piece_zero hJ (hm.symm ▸ vanish)
    subst J
    rintro e -
    rw [finrank_piece_bot_eq_choose]
    induction e with
    | zero => rwa [finrank_piece_bot_eq_choose] at hm
    | succ d ih =>
      obtain ⟨L, _, I, _, _, atSucc⟩ := h₃ d (Nat.zero_le d)
      have generated : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous d) ∧
          (⊥ : Ideal (MvPolynomial (Fin (n + 1)) L)) = Ideal.span s :=
        ⟨∅, fun _ hp => False.elim hp, by rw [Ideal.span_empty]⟩
      have upper := h₂ d (Nat.zero_le d) L ⊥ generated
        ((finrank_piece_bot_eq_choose n d L).trans ih)
      rw [← finrank_piece_bot_eq_choose n (d + 1) L]
      exact le_antisymm upper (atSucc.symm.le.trans (finrank_piece_anti bot_le _))
  have recurrence (d : ℕ) (hd : m ≤ d) : h (d + 1) = Nat.macaulayPow d (h d) := by
    obtain ⟨L, _, I, gen, atD, atSucc⟩ := h₃ d hd
    have hd' : 1 ≤ d := le_trans pos hd
    have capacity : h d ≤ (n + d).choose n := by
      rw [← atD, ← finrank_piece_bot_eq_choose n d L]
      exact finrank_piece_anti bot_le d
    obtain ⟨M, gens, first, second⟩ :=
      MvPolynomial.exists_span_monomial_finrank_piece_eq_and_finrank_piece_succ_eq_macaulayPow
        n d hd' (h d) capacity L
    apply le_antisymm
    · rw [← atSucc, ← atD]
      exact MvPolynomial.finrank_piece_succ_le_macaulayPow n d hd' L I (homogeneous_of_gen I gen)
    · exact second.symm.le.trans (h₂ d hd L M gens first)
  have start := hm₁.trans ((recurrence m le_rfl).trans (congrArg (Nat.macaulayPow m) hm.symm))
  have growth :=
    forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
      n m pos K J hJ start
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact hm
  | succ d hd ih => rw [growth d hd, recurrence d hd, ih]

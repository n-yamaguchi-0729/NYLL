/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialRelationMemSpanHomogeneousMemSpan
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialEvalNeZeroMacaulayPowFinrankPieceSupAddLe
import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomials

public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSupSpanSingletonSuccAddFinrankPieceEq

/-! # Equality for a generic hyperplane section -/

@[expose] public section

open AlgebraicGeometry.HilbertFunctor
open AlgebraicCurves.Foundations.Polynomial.Proofs
open MvPolynomial_finrank_piece_succ_le_macaulayPow.MacaulayRed (W finrank_homogeneousSubmodule)
open MvPolynomial_relation_mem_span_of_forall_isHomogeneous_mem_span.GotzRegD (exists_eq_sum_X_mul)

universe u

namespace MvPolynomial

section

variable {n : ℕ} {K : Type u} [Field K] {J : Ideal (MvPolynomial (Fin (n + 1)) K)}

theorem finrank_piece_succ_eq_zero {d : ℕ} (zero : Module.finrank K (piece J d) = 0) :
    Module.finrank K (piece J (d + 1)) = 0 := by
  apply Module.finrank_zero_iff.mpr
  apply (subsingleton_iff_forall_eq 0).mpr
  intro q
  obtain ⟨x, rfl⟩ := (W n K J (d + 1)).mkQ_surjective q
  erw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (x : MvPolynomial _ K) ∈ J
  obtain ⟨f, hf, eq⟩ := exists_eq_sum_X_mul d x.val x.property
  rw [eq]
  exact J.sum_mem fun i _ => J.mul_mem_left _ (mem_of_piece_vanishes zero _ (hf i))

theorem finrank_piece_bot_eq_choose (n d : ℕ) (K : Type u) [Field K] :
    Module.finrank K (piece (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) d) = (n + d).choose n := by
  have trivial : W n K ⊥ d = ⊥ := by
    apply bot_unique
    intro x hx
    change x.val ∈ (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) at hx
    exact Subtype.ext (Ideal.mem_bot.mp hx)
  refine (Submodule.quotEquivOfEqBot _ trivial).finrank_eq.trans ?_
  rw [finrank_homogeneousSubmodule, Macaulay.card_Mon]

theorem eq_bot_of_nonzero_piece_zero
    (gen : ∃ s : Set (MvPolynomial (Fin (n + 1)) K),
      (∀ p ∈ s, p.IsHomogeneous 0) ∧ J = Ideal.span s)
    (nonzero : Module.finrank K (piece J 0) ≠ 0) : J = ⊥ := by
  have dim : Module.finrank K (piece J 0) + Module.finrank K ↥(W n K J 0) =
      Module.finrank K ↥(homogeneousSubmodule (Fin (n + 1)) K 0) :=
    Submodule.finrank_quotient_add_finrank (W n K J 0)
  rw [finrank_homogeneousSubmodule, Macaulay.card_Mon] at dim
  simp only [Nat.add_zero, Nat.choose_self] at dim
  have zero : W n K J 0 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨s, hs, rfl⟩ := gen
  apply Ideal.span_eq_bot.mpr
  intro p hp
  have inside : (⟨p, hs p hp⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) K 0)) ∈
      W n K (Ideal.span s) 0 := Ideal.subset_span hp
  rw [zero, Submodule.mem_bot] at inside
  exact congrArg Subtype.val inside

end

theorem exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow
    (n m : ℕ) (K : Type u) [Field K] [Infinite K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ ∀ a : Fin (n + 1) → K, MvPolynomial.eval a G ≠ 0 →
      (∀ f : MvPolynomial (Fin (n + 1)) K, f.IsHomogeneous m → (∑ i, C (a i) * X i) * f ∈ J → f ∈
        J) ∧
      Module.finrank K (piece (J ⊔ Ideal.span {∑ i, C (a i) * X i}) (m + 1)) =
        Nat.macaulayPow m (Module.finrank K (piece (J ⊔ Ideal.span {∑ i, C (a i) * X i}) m)) ∧
      Nat.macaulayPow m (Module.finrank K (piece (J ⊔ Ideal.span {∑ i, C (a i) * X i}) m)) +
          Module.finrank K (piece J m) = Nat.macaulayPow m (Module.finrank K (piece J m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [Nat.Macaulay.macaulayPow_zero] at hmax
    have empty : Module.finrank K (piece J 0) = 0 := by
      by_contra nonzero
      rw [eq_bot_of_nonzero_piece_zero hJ nonzero, finrank_piece_bot_eq_choose] at hmax
      exact (Nat.choose_pos (Nat.le_succ n)).ne' hmax
    refine ⟨1, one_ne_zero, fun a _ => ⟨fun f hf _ => mem_of_piece_vanishes empty f hf,
      ?_, ?_⟩⟩
    · rw [Nat.Macaulay.macaulayPow_zero]
      exact Nat.eq_zero_of_le_zero ((finrank_piece_anti le_sup_left _).trans hmax.le)
    · rw [Nat.Macaulay.macaulayPow_zero, Nat.Macaulay.macaulayPow_zero, empty, add_zero]
  obtain ⟨s, hs, rfl⟩ := hJ
  have graded := homogeneousComponent_mem_span s (fun p hp => ⟨m, hs p hp⟩)
  obtain ⟨G, nonzero, bound⟩ :=
    exists_forall_eval_ne_zero_macaulayPow_finrank_piece_sup_add_le n m pos K _ graded
  refine ⟨G, nonzero, fun a ha => ?_⟩
  let ℓ : MvPolynomial (Fin (n + 1)) K := ∑ i, C (a i) * X i
  have linear : ℓ.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (a i) i
  obtain ⟨lower, criterion⟩ := hyperplane_piece_bound _ graded ℓ linear m
  have upper := finrank_piece_succ_le_macaulayPow n m pos K (Ideal.span s ⊔ Ideal.span {ℓ}) (by
    rw [← Ideal.span_union]
    apply homogeneousComponent_mem_span
    rintro p (hp | hp)
    · exact ⟨m, hs p hp⟩
    · exact ⟨1, (Set.mem_singleton_iff.mp hp).symm ▸ linear⟩)
  have generic : Nat.macaulayPow m (Module.finrank K (piece (Ideal.span s ⊔ Ideal.span {ℓ}) m)) +
      Module.finrank K (piece (Ideal.span s) m) ≤
      Nat.macaulayPow m (Module.finrank K (piece (Ideal.span s) m)) := bound a ha
  change (∀ p : MvPolynomial (Fin (n + 1)) K, p.IsHomogeneous m → ℓ * p ∈ Ideal.span s →
    p ∈ Ideal.span s) ∧ Module.finrank K (piece (Ideal.span s ⊔ Ideal.span {ℓ}) (m + 1)) =
    Nat.macaulayPow m (Module.finrank K (piece (Ideal.span s ⊔ Ideal.span {ℓ}) m)) ∧
    Nat.macaulayPow m (Module.finrank K (piece (Ideal.span s ⊔ Ideal.span {ℓ}) m)) +
      Module.finrank K (piece (Ideal.span s) m) =
        Nat.macaulayPow m (Module.finrank K (piece (Ideal.span s) m))
  refine ⟨criterion.mp ?_, ?_, ?_⟩ <;> omega

end MvPolynomial

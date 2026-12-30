/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialRelationMemSpanHomogeneousMemSpan
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSupSpanSingletonSuccAddFinrankPieceEq
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialEvalNeZeroMacaulayPowFinrankPieceSupAddLe
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialEvalNeZeroMemMulMem
import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomials

/-! # The second Macaulay step via a general hyperplane section -/

@[expose] public section

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open AlgebraicCurves.Foundations.Polynomial.Proofs
open MacaulaySuccessorNonvanishing.GotzRegW2
  (Jk span_range_eq secF secF_hom finrank_piece_secF isHomogeneous_linearForm homogeneous_of_gen)
attribute [local instance] MacaulaySuccessorNonvanishing.GotzRegW2.finite_Jk

universe u

/-- Use the finite family of section equations already used to test relations. -/
private theorem sectionEquations {n m : ℕ} {L : Type u} [Field L]
    (J : Ideal (MvPolynomial (Fin (n + 1)) L))
    (gen : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous (m + 1)) ∧
      J = Ideal.span s)
    (ℓ : MvPolynomial (Fin (n + 1)) L) (linear : ℓ.IsHomogeneous 1) :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) L),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous (m + 1)) ∧
        I = Ideal.span s) ∧
      ∀ j, Module.finrank L (piece I (m + 1 + j)) =
        Module.finrank L (piece (J ⊔ Ideal.span {ℓ}) (m + 1 + j)) := by
  let b := Module.finBasis L ↥(Jk J (m + 1))
  let F := fun i => (b i : MvPolynomial (Fin (n + 1)) L)
  have deg : ∀ i, (F i).IsHomogeneous (m + 1) := fun i => (b i).property.2
  refine ⟨_, ⟨Set.range (secF m F ℓ), ?_, rfl⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact secF_hom m F deg ℓ linear i
  · intro j
    have eq := finrank_piece_secF m F deg ℓ linear j
    rw [show Ideal.span (Set.range F) = J from span_range_eq J gen b] at eq
    exact eq

private theorem growthOverInfiniteField {n r : ℕ} {L : Type u} [Field L] [Infinite L] (N : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) L))
    (gen : ∃ s : Set (MvPolynomial (Fin (n + 1)) L), (∀ p ∈ s, p.IsHomogeneous (r + 1)) ∧
      J = Ideal.span s)
    (maximal : Module.finrank L (piece J (r + 1 + 1)) =
      Nat.macaulayPow (r + 1) (Module.finrank L (piece J (r + 1))))
    (size : Module.finrank L (piece J (r + 1)) = N) :
    Module.finrank L (piece J (r + 1 + 2)) =
      Nat.macaulayPow (r + 1 + 1) (Module.finrank L (piece J (r + 1 + 1))) := by
  let m := r + 1
  induction N using Nat.strong_induction_on generalizing J with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with zero | pos
    · have vanish := maximal.trans ((congrArg (Nat.macaulayPow m) (size.trans zero)).trans
        (Nat.Macaulay.macaulayPow_zero_right m))
      rw [finrank_piece_succ_eq_zero vanish, vanish, Nat.Macaulay.macaulayPow_zero_right]
    obtain ⟨P, hp, cut⟩ :=
      MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_and_finrank_piece_sup_eq_macaulayPow
        n m L J gen maximal
    obtain ⟨Q, hq, colon⟩ :=
      MvPolynomial.exists_forall_eval_ne_zero_mem_of_mul_mem_of_finrank_piece_succ_eq_macaulayPow
        n m L J gen maximal
    obtain ⟨a, ha⟩ := MvPolynomial.exists_eval_ne_zero_of_ne_zero (mul_ne_zero hp hq)
    rw [map_mul] at ha
    obtain ⟨_, grow, balance⟩ := cut a (left_ne_zero_of_mul ha)
    let ℓ : MvPolynomial (Fin (n + 1)) L := ∑ i, C (a i) * X i
    have linear : ℓ.IsHomogeneous 1 := isHomogeneous_linearForm a
    have add := finrank_piece_succ_eq_add J (homogeneous_of_gen J gen) ℓ linear (m + 1)
      (colon a (right_ne_zero_of_mul ha) (m + 1) (Nat.le_succ m))
    obtain ⟨I, generators, same⟩ := sectionEquations J gen ℓ linear
    have drop : Module.finrank L (piece I m) < N := by
      rw [same 0, ← size]
      exact Nat.Macaulay.lt_of_macaulayPow_add_le balance.le (size.symm ▸ pos)
    have initial : Module.finrank L (piece I (m + 1)) =
        Nat.macaulayPow m (Module.finrank L (piece I m)) := by
      rw [same 1, same 0]
      exact grow
    have raised := ih _ drop I generators initial rfl
    rw [same 2, same 1] at raised
    have diff : Module.finrank L (piece (J ⊔ Ideal.span {ℓ}) (m + 1)) =
        Nat.macaulayPow m (Module.finrank L (piece J m)) - Module.finrank L (piece J m) :=
      grow.trans (by rw [← balance, Nat.add_sub_cancel])
    rw [add, raised, diff, maximal, Nat.Macaulay.macaulayPow_macaulayPow]

theorem MvPolynomial.finrank_piece_add_two_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    Module.finrank K (piece J (m + 2)) = Nat.macaulayPow (m + 1) (Module.finrank K (piece J (m +
      1))) := by
  cases m with
  | zero =>
    rw [Nat.Macaulay.macaulayPow_zero] at hmax
    rw [finrank_piece_succ_eq_zero hmax, hmax, Nat.Macaulay.macaulayPow_zero_right]
  | succ r =>
    let L := AlgebraicClosure K
    let f : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin (n + 1)) L :=
      MvPolynomial.map (algebraMap K L)
    obtain ⟨_, equiv⟩ := exists_linearEquiv_baseChange_piece_map n K L J (homogeneous_of_gen J hJ)
    have rank (d : ℕ) : Module.finrank L (piece (J.map f) d) = Module.finrank K (piece J d) := by
      obtain ⟨e, _⟩ := equiv d
      rw [← e.finrank_eq, Module.finrank_baseChange]
    rw [← rank, ← rank]
    refine growthOverInfiniteField (r := r) _ _ ?_ ?_ rfl
    · obtain ⟨s, hs, rfl⟩ := hJ
      refine ⟨f '' s, ?_, Ideal.map_span _ _⟩
      rintro _ ⟨p, hp, rfl⟩
      exact (hs p hp).map _
    · rw [rank, rank]
      exact hmax

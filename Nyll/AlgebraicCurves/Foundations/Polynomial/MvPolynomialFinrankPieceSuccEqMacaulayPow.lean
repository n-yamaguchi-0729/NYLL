/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.Rat

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomials
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceAddTwoEqMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomialSubspace

/-! # Persistence by multiplication with the ideal of variables -/

@[expose] public section

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open AlgebraicCurves.Foundations.Polynomial.Proofs
open MacaulaySuccessorNonvanishing.GotzRegW2
  (finrank_piece_eq_of_Ik_eq Ik_mono)

universe u

/-- Multiplying an ideal generated in degree m by the irrelevant ideal shifts its
generating degree by one and leaves all higher homogeneous quotients unchanged. -/
theorem MvPolynomial.raise_generating_degree {n m : ℕ} {K : Type u} [Field K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K),
      (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s) :
    (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous (m + 1)) ∧
      J * idealOfVars (Fin (n + 1)) K = Ideal.span s) ∧
    ∀ d, m < d → Module.finrank K (piece (J * idealOfVars (Fin (n + 1)) K) d) =
      Module.finrank K (piece J d) := by
  obtain ⟨s, hs, rfl⟩ := hJ
  constructor
  · rw [show idealOfVars (Fin (n + 1)) K = Ideal.span (Set.range (X : Fin (n + 1) →
        MvPolynomial (Fin (n + 1)) K)) from rfl, Ideal.span_mul_span]
    refine ⟨_, ?_, rfl⟩
    rintro _ ⟨p, hp, _, ⟨i, rfl⟩, rfl⟩
    exact (hs p hp).mul (isHomogeneous_X K i)
  intro d hd
  apply finrank_piece_eq_of_Ik_eq
  refine le_antisymm (Ik_mono Ideal.mul_le_left d) ?_
  intro x hx
  change (x : MvPolynomial _ K) ∈ Ideal.span s at hx
  change (x : MvPolynomial _ K) ∈ Ideal.span s * idealOfVars _ K
  have proj : homogeneousComponent d (x : MvPolynomial (Fin (n + 1)) K) = x.val := by
    rw [homogeneousComponent_of_mem x.property, ite_eq_left rfl]
  obtain ⟨N, f, g, rep⟩ := Submodule.mem_span_set'.mp hx
  rw [← proj, ← rep, map_sum]
  apply Ideal.sum_mem
  intro i _
  have split := homogeneousComponent_mul_of_isHomogeneous_right (hs _ (g i).property)
    (f i) (d - m)
  rw [Nat.add_sub_of_le hd.le] at split
  rw [smul_eq_mul, split, mul_comm (homogeneousComponent (d - m) (f i))]
  apply Ideal.mul_mem_mul (Ideal.subset_span (g i).property)
  rw [← pow_one (idealOfVars _ _), mem_pow_idealOfVars_iff']
  intro a ha
  exact (homogeneousComponent_isHomogeneous (d - m) (f i)).coeff_eq_zero (by omega)

theorem MvPolynomial.forall_finrank_piece_succ_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
    (n m : ℕ) (hm : 1 ≤ m) (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s)
    (hmax : Module.finrank K (piece J (m + 1)) = Nat.macaulayPow m (Module.finrank K (piece J m))) :
    ∀ e : ℕ, m ≤ e → Module.finrank K (piece J (e + 1)) = Nat.macaulayPow e (Module.finrank K
      (piece J e)) := by
  intro e he
  have distance := Nat.exists_eq_add_of_le he
  clear he
  obtain ⟨k, rfl⟩ := distance
  induction k generalizing m J with
  | zero => exact hmax
  | succ k ih =>
    obtain ⟨generated, same⟩ := MvPolynomial.raise_generating_degree J hJ
    have step :=
      MvPolynomial.finrank_piece_add_two_eq_macaulayPow_of_finrank_piece_succ_eq_macaulayPow
      n m K J hJ hmax
    have start : Module.finrank K (piece (J * idealOfVars _ K) (m + 1 + 1)) =
        Nat.macaulayPow (m + 1) (Module.finrank K (piece (J * idealOfVars _ K) (m + 1))) := by
      rw [same (m + 1 + 1) (by omega), same (m + 1) (by omega)]
      exact step
    rw [show m + (k + 1) = m + 1 + k by omega, ← same (m + 1 + k + 1) (by omega),
      ← same (m + 1 + k) (by omega)]
    exact ih (m := m + 1) (J := J * idealOfVars _ K) (by omega) generated start

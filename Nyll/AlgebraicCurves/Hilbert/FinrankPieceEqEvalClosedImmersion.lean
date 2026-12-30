/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.NormCast
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.SmallFieldModel
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.SchemeTheory.RingTheory.Polynomial.NatEqMacaulayPowLeMacaulayPow
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialLeFinrankPiece
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSupSpanSingletonSuccAddFinrankPieceEq
public import Nyll.AlgebraicCurves.Hilbert.MemXPowMulMem
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialSumCMulXMulMemImp

/-! # Uniform regularity for equations on a projective fibre

An eventual dimension polynomial gives a uniform lower bound, by the
numerical Macaulay criterion. Apply it also to the hyperplane section.
Equality in one degree then forces equality in the previous degree.
-/

@[expose] public section

open MvPolynomial CategoryTheory AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicCurves.Hilbert.Proofs.HilbertPolynomialRanks.GotzReg

/-- A polynomial eventually giving the dimensions of a homogeneous quotient. -/
abbrev IsHilbPoly (n : ℕ) (P : Polynomial ℚ) : Prop :=
  ∃ (k : Type) (_ : Field k) (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
    (∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) ∧
    ∃ d, ∀ i ≥ d, (Module.finrank k (piece I i) : ℚ) = P.eval (i : ℚ)

end AlgebraicCurves.Hilbert.Proofs.HilbertPolynomialRanks.GotzReg

namespace AlgebraicGeometry.HilbertFunctor

universe u

/-- A dimension sequence needs only the numerical growth inequality. -/
private def GrowthModel (P : Polynomial ℚ) (a : ℕ → ℕ) : Prop :=
  (∀ d ≥ 1, a (d + 1) ≤ Nat.macaulayPow d (a d)) ∧
  ∃ m, ∀ d ≥ m, (a d : ℚ) = P.eval (d : ℚ)

private theorem lowerBound (n : ℕ) (P : Polynomial ℚ) :
    ∃ m : ℕ, ∀ (k : Type u) [Field k] (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
      (∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) →
      (∃ t, ∀ d ≥ t, (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ)) →
      ∀ d ≥ m, P.eval (d : ℚ) ≤ (Module.finrank k (piece I d) : ℚ) := by
  by_cases possible : ∃ a, GrowthModel P a
  · obtain ⟨a, growth, t, eval⟩ := possible
    obtain ⟨r, maximal⟩ :=
      Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow a 1 le_rfl growth
    let g := max t (r + 1)
    refine ⟨g, ?_⟩
    intro k _ I graded realized d hd
    obtain ⟨u, value⟩ := realized
    have same : ∃ v, ∀ i ≥ v, Module.finrank k (piece I i) = a i := by
      refine ⟨max u t, fun i hi => ?_⟩
      obtain ⟨hu, ht⟩ := max_le_iff.mp hi
      exact_mod_cast (value i hu).trans (eval i ht).symm
    have bound := le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq
      n g ((show 1 ≤ r + 1 from Nat.succ_pos r).trans (le_max_right _ _)) a
      (fun i hi => maximal i (Nat.le_of_succ_le ((le_max_right _ _).trans hi)))
      k I graded same d hd
    rw [← eval d ((le_max_left _ _).trans hd)]
    exact_mod_cast bound
  · refine ⟨0, ?_⟩
    intro k _ I graded realized
    exact (possible ⟨fun d => Module.finrank k (piece I d),
      fun d hd => finrank_piece_succ_le_macaulayPow n d hd k I graded, realized⟩).elim

private theorem cutGraded {n : ℕ} {k : Type u} [Field k]
    (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (graded : ∀ p ∈ I, ∀ i, homogeneousComponent i p ∈ I)
    (L : MvPolynomial (Fin (n + 1)) k) (linear : L.IsHomogeneous 1) :
    ∀ p ∈ I ⊔ Ideal.span {L}, ∀ i, homogeneousComponent i p ∈ I ⊔ Ideal.span {L} := by
  let D := homogeneousSubmodule (Fin (n + 1)) k
  have h : I.IsHomogeneous D := by
    intro i p hp
    exact (decomposition.decompose'_apply p i).symm ▸ graded p hp i
  have cut : (Ideal.span {L}).IsHomogeneous D :=
    Ideal.homogeneous_span D _ (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨1, hx.symm ▸ linear⟩)
  intro p hp i
  rw [← decomposition.decompose'_apply p i]
  exact (h.sup cut) i hp

theorem exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq
    (n : ℕ) (P : Polynomial ℚ) :
    ∃ G : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (Z : Scheme.{u}) (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)),
      IsClosedImmersion ι → ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
        (∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) → ChartCriterion ι I →
        (∃ t, ∀ d ≥ t, (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ)) →
        ∀ d ≥ G, (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ) := by
  let Q := P - P.comp (Polynomial.X - 1)
  have diff (i : ℕ) : Q.eval ((i + 1 : ℕ) : ℚ) = P.eval ((i + 1 : ℕ) : ℚ) - P.eval (i : ℚ) := by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_one, Nat.cast_succ, add_sub_cancel_right]
  obtain ⟨a, ambient⟩ := lowerBound.{u} n P
  obtain ⟨b, hyperplane⟩ := lowerBound.{u} n Q
  refine ⟨max a b, ?_⟩
  intro k _ _ Z ι _ I graded test poly d hd
  have lower := ambient k I graded poly
  obtain ⟨t, stable⟩ := poly
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨v, regular⟩ := exists_forall_sum_C_mul_X_mul_mem_imp_of_forall_exists_X_pow_mul_mem
    n k I graded (mem_of_forall_exists_X_pow_mul_mem_of_forall_mem_iff_app_awayToSection_eq_zero
      n k Z ι I test)
  let L := ∑ i, C (v i) * X i
  have linear : L.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (v i) i
  let J := I ⊔ Ideal.span {L}
  have slice (i : ℕ) : (Module.finrank k (piece J (i + 1)) : ℚ) =
      (Module.finrank k (piece I (i + 1)) : ℚ) - Module.finrank k (piece I i) := by
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast finrank_piece_sup_span_singleton_succ_add_finrank_piece_eq_of_forall_mul_mem_imp
      n k I graded L linear regular i
  have cutPoly : ∃ r, ∀ i ≥ r, (Module.finrank k (piece J i) : ℚ) = Q.eval (i : ℚ) := by
    refine ⟨t + 1, ?_⟩
    rintro (_ | i) hi
    · exact (Nat.not_succ_le_zero t hi).elim
    · have ht := Nat.le_of_succ_le_succ hi
      rw [slice, diff, stable i ht, stable _ (ht.trans (Nat.le_succ i))]
  have cut := hyperplane k J (cutGraded I graded L linear) cutPoly
  obtain ⟨ha, hb⟩ := max_le_iff.mp hd
  refine Nat.decreasingInduction'
    (motive := fun i => (Module.finrank k (piece I i) : ℚ) = P.eval (i : ℚ))
    (fun i _ hi hsucc => ?_) (le_max_left d t) (stable _ (le_max_right d t))
  have step := cut (i + 1) ((hb.trans hi).trans (Nat.le_succ i))
  rw [slice, diff, hsucc] at step
  exact le_antisymm (by linarith only [step]) (lower i (ha.trans hi))

end AlgebraicGeometry.HilbertFunctor

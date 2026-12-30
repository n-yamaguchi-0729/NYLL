/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.SchemeTheory.RingTheory.Polynomial.NatEqMacaulayPowLeMacaulayPow
public import Nyll.SchemeTheory.RingTheory.Polynomial.NatPolynomialEvalEqEqMacaulayPow
public import Nyll.AlgebraicCurves.Hilbert.MemXPowMulMem

/-! # The homogeneous core of the chart equations -/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Every homogeneous quotient over a field has an eventual dimension polynomial. -/
theorem eventual_piece_polynomial {n : ℕ} {k : Type u} [Field k]
    (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (graded : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) :
    ∃ P : Polynomial ℚ, ∃ D : ℕ, ∀ d ≥ D,
        (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ) := by
  let dim := fun d => Module.finrank k (piece I d)
  obtain ⟨m, stable⟩ := Nat.exists_forall_eq_macaulayPow_of_forall_le_macaulayPow dim 1 le_rfl
    (fun d hd => finrank_piece_succ_le_macaulayPow n d hd k I graded)
  obtain ⟨P, eq⟩ := Nat.exists_polynomial_forall_eval_eq_of_forall_eq_macaulayPow dim (m + 1)
    (Nat.succ_pos m) (fun d hd => stable d (Nat.le_of_succ_le hd))
  exact ⟨P, m + 1, eq⟩

theorem exists_ideal_forall_mem_iff_app_awayToSection_eq_zero_and_polynomial
    (n : ℕ) (k : Type u) [Field k] (Zk : Scheme.{u})
    (ιk : Zk ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) (_hιk : IsClosedImmersion ιk) :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) k),
      (∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) ∧ ChartCriterion ιk I ∧
      ∃ P : Polynomial ℚ, ∃ D : ℕ, ∀ d ≥ D,
        (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ) := by
  let J := ⨅ i, RingHom.ker (chartEvaluation ιk i)
  let C := J.homogeneousCore (homogeneousSubmodule (Fin (n + 1)) k)
  have graded : ∀ p ∈ C.toIdeal, ∀ d, homogeneousComponent d p ∈ C.toIdeal := by
    intro p hp d
    rw [← MvPolynomial.decomposition.decompose'_apply p d]
    exact C.isHomogeneous d hp
  refine ⟨C.toIdeal, graded, (chartCriterion_iff ιk C.toIdeal).mpr ?_,
    eventual_piece_polynomial C.toIdeal graded⟩
  intro d F hF
  have core : F ∈ C.toIdeal ↔ F ∈ J :=
    ⟨fun h => Ideal.toIdeal_homogeneousCore_le (homogeneousSubmodule (Fin (n + 1)) k) J h,
      fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hF⟩ h⟩
  rw [core]
  simp only [J, Submodule.mem_iInf, RingHom.mem_ker]

end AlgebraicGeometry.HilbertFunctor

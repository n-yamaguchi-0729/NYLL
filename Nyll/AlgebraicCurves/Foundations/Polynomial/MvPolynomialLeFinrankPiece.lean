/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Push
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MvPolynomialFinrankPieceSuccLeMacaulayPow
public import Nyll.SchemeTheory.RingTheory.Polynomial.Macaulay
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic

/-! # Descending the Hilbert function bound from the stable range -/

@[expose] public section

open MvPolynomial AlgebraicGeometry.HilbertFunctor

universe u

theorem MvPolynomial.le_finrank_piece_of_forall_succ_eq_macaulayPow_of_eventually_eq
    (n g : ℕ) (hg : 1 ≤ g) (H : ℕ → ℕ)
    (hH : ∀ e : ℕ, g ≤ e → H (e + 1) = Nat.macaulayPow e (H e))
    (K : Type u) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hJ : ∀ p ∈ J, ∀ i : ℕ, homogeneousComponent i p ∈ J)
    (hev : ∃ D : ℕ, ∀ e : ℕ, D ≤ e → Module.finrank K (piece J e) = H e) :
    ∀ d : ℕ, g ≤ d → H d ≤ Module.finrank K (piece J d) := by
  obtain ⟨D, stable⟩ := hev
  intro d hd
  refine Nat.decreasingInduction'
    (motive := fun i => H i ≤ Module.finrank K (piece J i))
    (fun i _ hdi ih => ?_) (le_max_left d D) (stable _ (le_max_right d D)).ge
  have hgi := hd.trans hdi
  have hi := hg.trans hgi
  have hmono : StrictMono (Nat.macaulayPow i) :=
    fun _ _ h => Nat.macaulayPow_lt_macaulayPow_of_lt hi h
  apply hmono.le_iff_le.mp
  rw [← hH i hgi]
  exact ih.trans (MvPolynomial.finrank_piece_succ_le_macaulayPow n i hi K J hJ)

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Tactic.Ext

/-! # Homogeneous quotients with a fixed Hilbert function

An ideal determines every quotient and hence its finiteness. A Hilbert
point records only homogeneity and the projectivity and rank condition
on each degree. The same rank condition is used for arbitrary modules.
-/

@[expose] public section

open MvPolynomial

instance MvPolynomial.finiteHomogeneousSubmodule (σ A : Type*) [CommSemiring A] [Finite σ]
    (d : ℕ) : Module.Finite A ↥(homogeneousSubmodule σ A d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

namespace AlgebraicGeometry.HilbertFunctor

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Homogeneous relations of degree d. -/
noncomputable abbrev relations {σ : Type*} (I : Ideal (MvPolynomial σ A)) (d : ℕ) :=
  (I.restrictScalars A).comap (homogeneousSubmodule σ A d).subtype

/-- Degree component modulo the homogeneous relations. -/
noncomputable abbrev piece {σ : Type*} (I : Ideal (MvPolynomial σ A)) (d : ℕ) :=
  ↥(homogeneousSubmodule σ A d) ⧸ relations I d

/-- Local rank condition for the module. -/
def HasRank (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (r : ℕ) : Prop :=
  Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r

theorem HasRank.transport {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] {r : ℕ} (h : HasRank A M r) (e : M ≃ₗ[A] N) :
    HasRank A N r := by
  have : Module.Projective A M := h.1
  exact ⟨Module.Projective.of_equiv e,
    fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (h.2 p)⟩

theorem HasRank.congr {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : M ≃ₗ[A] N) (r : ℕ) :
    HasRank A M r ↔ HasRank A N r :=
  ⟨fun h => h.transport e, fun h => h.transport e.symm⟩

/-- Projective graded quotients with a specified local rank in every degree. -/
@[ext] structure Point (A : Type*) [CommRing A] (n : ℕ) (h : ℕ → ℕ) where
  /-- Ideal defining the family. -/
  I : Ideal (MvPolynomial (Fin (n + 1)) A)
  /-- Homogeneity of the ideal. -/
  homogeneous : ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I
  /-- Prescribed ranks of the graded components. -/
  pieces : ∀ d, HasRank A (piece I d) (h d)

variable {h : ℕ → ℕ} (P : Point A n h)

theorem Point.finite_piece (d : ℕ) : Module.Finite A (piece P.I d) :=
  Module.Finite.quotient A (relations P.I d)

theorem Point.projective_piece (d : ℕ) : Module.Projective A (piece P.I d) :=
  (P.pieces d).1

theorem Point.rankAtStalk_piece (d : ℕ) (p : PrimeSpectrum A) :
    Module.rankAtStalk (piece P.I d) p = h d :=
  (P.pieces d).2 p

/-- The quotient is unconstrained below the truncation degree. -/
noncomputable def hilbertFunctionOf (n : ℕ) (p : Polynomial ℚ) (cutoff d : ℕ) : ℕ :=
  if d < cutoff then (n + d).choose n else Int.toNat ⌊p.eval (d : ℚ)⌋

end AlgebraicGeometry.HilbertFunctor

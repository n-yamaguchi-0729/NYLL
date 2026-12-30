/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleIdealProjectiveRankAtStalkEqIff
import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous

/-! # The maximal rank locus in the next degree

Base change identifies the fibres of a graded piece with pieces of
the extended ideal. The general rank-locus ideal then imposes precisely
the required projectivity and rank on every target algebra.
-/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial
open scoped TensorProduct

private theorem pieceEquiv {n : ℕ} {A : Type} [CommRing A]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (graded : ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I)
    (B : Type) [CommRing B] [Algebra A B] (d : ℕ) :
    Nonempty (B ⊗[A] piece I d ≃ₗ[B] piece (I.map (MvPolynomial.map (algebraMap A B))) d) :=
  ⟨((exists_linearEquiv_baseChange_piece_map n A B I graded).2 d).choose⟩

theorem exists_ideal_forall_projective_piece_succ_iff
    (n m q r : ℕ)
    (hmax : ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s) →
      Module.finrank K (piece J m) = q → Module.finrank K (piece J (m + 1)) ≤ r)
    (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ I = Ideal.span s)
    (hproj : Module.Projective A (piece I m))
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I m) p = q) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) ∧
        ∀ 𝔮 : PrimeSpectrum B,
          Module.rankAtStalk (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) 𝔮 = r) ↔
      ∀ a ∈ 𝔞, algebraMap A B a = 0 := by
  obtain ⟨s, hs, eq⟩ := hI
  have graded : ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I := by
    rw [eq]
    exact homogeneousComponent_mem_span s fun f hf => ⟨m, hs f hf⟩
  suffices bound : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] piece I (m + 1)) ≤ r by
    obtain ⟨J, universal⟩ :=
      Module.exists_ideal_forall_projective_and_rankAtStalk_eq_iff.{0, 0, 0}
        A (piece I (m + 1)) r bound
    refine ⟨J, fun B _ _ => ?_⟩
    obtain ⟨e⟩ := pieceEquiv I graded B (m + 1)
    exact (HasRank.congr e r).symm.trans (universal B)
  intro p
  have : Module.Projective A (piece I m) := hproj
  let k := p.asIdeal.ResidueField
  let φ := MvPolynomial.map (algebraMap A k) (σ := Fin (n + 1))
  obtain ⟨e⟩ := pieceEquiv I graded k (m + 1)
  obtain ⟨f⟩ := pieceEquiv I graded k m
  rw [e.finrank_eq]
  refine hmax k (I.map φ) ⟨φ '' s, ?_, ?_⟩ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (hs g hg).map _
  · rw [eq, Ideal.map_span]
  · rw [← f.finrank_eq, ← hrank p, Module.rankAtStalk_eq]

end AlgebraicGeometry.HilbertFunctor

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Sym.Card
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.PointIEqSpanSurjective

/-! # The point associated to an eventual Hilbert polynomial -/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial

universe u

theorem exists_point_hilbertFunctionOf_forall_mem_iff_of_forall_finrank_piece_eq
    (n : ℕ) (k : Type u) [Field k] (P : Polynomial ℚ) (m : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (_ : ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I)
    (hP : ∀ d : ℕ, m ≤ d → (Module.finrank k (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ q : Point k n (hilbertFunctionOf n P m),
      ∀ (d : ℕ), m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) k), F.IsHomogeneous d → (F ∈ q.I ↔ F ∈
        I) := by
  let q (d : ℕ) := (relations I d).mkQ
  have rank (d : ℕ) (hd : m ≤ d) (p : PrimeSpectrum k) :
      Module.rankAtStalk (piece I d) p = hilbertFunctionOf n P m d := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    change Module.finrank k (piece I d) = _
    rw [hilbertFunctionOf, ite_eq_right (not_lt.mpr hd),
      ← hP d hd, Int.floor_natCast, Int.toNat_natCast]
  have criterion (d : ℕ) (f : ↥(homogeneousSubmodule (Fin (n + 1)) k d)) :
      q d f = 0 ↔ f.val ∈ I :=
    Submodule.Quotient.mk_eq_zero (relations I d)
  obtain ⟨pt, eq⟩ := exists_point_I_eq_span_of_forall_surjective_of_forall_projective
    n m k (hilbertFunctionOf n P m) (fun d hd => ite_eq_left hd)
    (piece I) q (fun _ _ => inferInstance) (fun _ _ => inferInstance)
    rank (fun d _ => (relations I d).mkQ_surjective)
    (fun d _ f hf e g hg zero => (criterion _ _).mpr
      (I.mul_mem_left g ((criterion d ⟨f, hf⟩).mp zero)))
  refine ⟨pt, fun d hd f hf => ?_⟩
  rw [eq]
  constructor
  · intro mem
    refine (Ideal.span_le.mpr ?_ : Ideal.span _ ≤ I) mem
    rintro g ⟨j, hj, _, zero⟩
    exact (criterion j ⟨g, hj⟩).mp zero
  · intro mem
    exact Ideal.subset_span ⟨d, hf, hd, (criterion _ _).mpr mem⟩

end AlgebraicGeometry.HilbertFunctor

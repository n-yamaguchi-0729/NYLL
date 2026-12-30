/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisedAbelianScheme
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Hilbert.IdealMemIffAppAwayToSectionEqZeroPolynomial
public import Nyll.AlgebraicCurves.Hilbert.PointHilbertFunctionOfMemIff
public import Nyll.AlgebraicCurves.Hilbert.FibreH0RankTensorPowEqHilbertFunctionOf
public import Nyll.AlgebraicCurves.Hilbert.FinrankPieceEqEvalClosedImmersion

/-! # Uniform truncation of the equations of a projective fibre -/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

theorem exists_point_forall_mem_iff_of_isClosedImmersion_of_forall_geomFibreH0Finrank_eq_eval
    (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ m ≥ D, ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (Z : Scheme.{u}) (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)),
      IsClosedImmersion ι → ∀ (L : Z.Modules), Scheme.Modules.IsInvertible L →
      ∀ b : L.ProjPresentation (ι ≫ ProjSpace.π k n) n, b.toProj = ι →
      (∃ r, ∀ d ≥ r, (iteratedTensorRank (ι ≫ ProjSpace.π k n) L d : ℚ) = P.eval (d : ℚ)) →
      ∃ q : Point k n (hilbertFunctionOf n P m), ChartAgreement ι q.I m := by
  obtain ⟨D, bound⟩ :=
    exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq n P
  refine ⟨D, ?_⟩
  intro m hm k _ _ Z ι closed L line b eq poly
  obtain ⟨I, graded, test, _⟩ :=
    exists_ideal_forall_mem_iff_app_awayToSection_eq_zero_and_polynomial n k Z ι closed
  have agree : ChartAgreement ι I 0 := fun d _ => test d
  obtain ⟨t, ranks⟩ := eventual_sections_rank ι closed agree L line b eq
  obtain ⟨r, value⟩ := poly
  have stable := bound k Z ι closed I graded test ⟨max t r, fun d hd => by
    obtain ⟨ht, hr⟩ := max_le_iff.mp hd
    rw [← ranks d ht]
    exact value d hr⟩
  obtain ⟨q, same⟩ := exists_point_hilbertFunctionOf_forall_mem_iff_of_forall_finrank_piece_eq
    n k P m I graded (fun d hd => stable d (hm.trans hd))
  exact ⟨q, fun d hd p hp => (same d hd p hp).trans (test d p hp)⟩

end AlgebraicGeometry.HilbertFunctor

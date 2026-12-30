/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.CoverFinrankPieceEqClosedImmersionFlatFinitePresentation
public import Nyll.AlgebraicCurves.Hilbert.IdealMemIffAppAwayToSectionEqZeroPolynomial
public import Nyll.AlgebraicCurves.Hilbert.PointHilbertFunctionOfMemIff
public import Nyll.SchemeTheory.ProjectiveSpace.BaseChange
public import Nyll.AlgebraicCurves.Hilbert.FinrankPieceEqEvalClosedImmersion
public import Nyll.AlgebraicCurves.Hilbert.FibreH0RankTensorPowEqHilbertFunctionOf

/-! # Uniform Hilbert points on geometric fibres -/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial CategoryTheory CategoryTheory.Limits
open AlgebraicCurves.Hilbert.Proofs.HilbertPolynomialRanks.GotzReg

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {n : ℕ} {A : Type u} [CommRing A] {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))

private theorem uniformize (n : ℕ) (P : Polynomial ℚ) :
    ∃ d, ∀ m ≥ d, ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (Y : Scheme.{u}) (j : Y ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)),
      IsClosedImmersion j →
      ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
        (∀ p ∈ I, ∀ i, homogeneousComponent i p ∈ I) → ChartCriterion j I →
        (∃ r, ∀ i ≥ r, (Module.finrank k (piece I i) : ℚ) = P.eval (i : ℚ)) →
        ∃ q : Point k n (hilbertFunctionOf n P m), ChartAgreement j q.I m := by
  obtain ⟨d, bound⟩ :=
    exists_forall_finrank_piece_eq_eval_of_isClosedImmersion_of_forall_mem_iff_of_eventually_eq n P
  refine ⟨d, ?_⟩
  intro m hm k _ _ Y j closed I graded chart poly
  have ranks := bound k Y j closed I graded chart poly
  obtain ⟨q, eq⟩ := exists_point_hilbertFunctionOf_forall_mem_iff_of_forall_finrank_piece_eq n k P
    m I graded (fun i hi => ranks i (hm.trans hi))
  exact ⟨q, fun i hi F hF => (eq i hi F hF).trans (chart i F hF)⟩

theorem exists_uniform_cover_geomFibre_ideal_eq_point (n : ℕ) :
    ∃ D : Polynomial ℚ → ℕ, ∀ (A : Type u) [CommRing A]
      (Z : Scheme.{u}) (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A)),
      IsClosedImmersion ι → Flat (ι ≫ ProjSpace.π A n) →
      LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n) →
      ∃ (J : Type) (_ : Fintype J) (r : J → A), Ideal.span (Set.range r) = ⊤ ∧
        ∀ j, ∃ (P : Polynomial ℚ) (_ : IsHilbPoly n P), ∀ m ≥ D P,
          ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra A k],
            IsUnit (algebraMap A k (r j)) →
            ∃ (q : Point k n (hilbertFunctionOf n P m)) (Y : Scheme.{u})
              (i : Y ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k)) (e : Y ⟶ Z),
              IsClosedImmersion i ∧
              IsPullback e (i ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n)
                (Spec.map (CommRingCat.ofHom (algebraMap A k))) ∧
              e ≫ ι = i ≫ ProjSpace.map A k n ∧ ChartAgreement i q.I m := by
  refine ⟨fun P => (uniformize.{u} n P).choose, ?_⟩
  intro A _ Z ι closed flat finite
  obtain ⟨J, hj, r, spans, cover⟩ :=
    exists_cover_forall_finrank_piece_eq_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
      n A Z ι closed flat finite
  refine ⟨J, hj, r, spans, fun j => ?_⟩
  obtain ⟨P, witness, d, localRank⟩ := cover j
  refine ⟨P, witness, ?_⟩
  intro m hm k _ _ _ hu
  let square := IsPullback.of_hasPullback ι (ProjSpace.map A k n)
  have outer := square.paste_vert (ProjSpace.isPullback_map A k n)
  let i := pullback.snd ι (ProjSpace.map A k n)
  have hi : IsClosedImmersion i := inferInstance
  obtain ⟨I, graded, chart, _⟩ :=
    exists_ideal_forall_mem_iff_app_awayToSection_eq_zero_and_polynomial n k _ i hi
  have ranks := localRank k hu _ i _ hi outer square.w I graded chart
  obtain ⟨q, agree⟩ := (uniformize.{u} n P).choose_spec m hm k _ i hi I graded chart ⟨d, ranks⟩
  exact ⟨q, _, i, _, hi, outer, square.w, agree⟩

end AlgebraicGeometry.HilbertFunctor

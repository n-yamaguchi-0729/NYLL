/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.CoverFinrankPieceEqClosedImmersionFlatNoetherian
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceFgSubalgebraClosedImmersionFlatPullbackCompMap
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpacePullbackCompCompEqMap
public import Nyll.AlgebraicCurves.Hilbert.FinrankPieceEqEvalClosedImmersion

/-! # Transporting a Hilbert rank cover along an arbitrary base change -/

@[expose] public section

namespace AlgebraicGeometry.HilbertFunctor

open CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicCurves.Hilbert.Proofs.HilbertPolynomialRanks.GotzReg

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {n : ℕ} {A : Type u} [CommRing A] {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))

theorem RankCover.pullback (cover : RankCover ι)
    {B : Type u} [CommRing B] [Algebra A B] {W : Scheme.{u}}
    (i : W ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) B)) (g : W ⟶ Z)
    (square : IsPullback g (i ≫ ProjSpace.π B n) (ι ≫ ProjSpace.π A n)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    («over» : g ≫ ι = i ≫ ProjSpace.map A B n) : RankCover i := by
  obtain ⟨J, finite, r, spans, localRanks⟩ := cover
  refine ⟨J, finite, algebraMap A B ∘ r, ?_, fun j => ?_⟩
  · rw [Set.range_comp, ← Ideal.map_span, spans, Ideal.map_top]
  obtain ⟨P, witness, D, test⟩ := localRanks j
  refine ⟨P, witness, D, ?_⟩
  intro k _ _ _ unit Y u e closed pb compatible
  let : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨outer, comm⟩ := ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower
    B k ι i u g e square «over» pb compatible
  exact test k unit Y u (e ≫ g) closed outer comm

theorem
  exists_cover_forall_finrank_piece_eq_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
    (n : ℕ) (A : Type u) [CommRing A] (Z : Scheme.{u})
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) A))
    (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ ProjSpace.π A n))
    (hfp : LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n)) : RankCover ι := by
  obtain ⟨R, fg, X, j, g, closed, flat, _, square, «over»⟩ :=
    ProjSpace.exists_fg_subalgebra_flat_closedImmersion_pullback n Z ι hι hfl hfp
  have : Algebra.FiniteType ℤ ↥R := (Subalgebra.fg_iff_finiteType R).mp fg
  have : IsNoetherianRing ↥R := Algebra.FiniteType.isNoetherianRing ℤ ↥R
  exact RankCover.pullback j
    (exists_cover_forall_finrank_piece_eq_of_isClosedImmersion_of_flat_of_isNoetherianRing
      n ↥R X j closed flat) ι g square «over»

end AlgebraicGeometry.HilbertFunctor

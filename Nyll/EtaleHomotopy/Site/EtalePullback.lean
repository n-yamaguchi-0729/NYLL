/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.InverseImage
public import Nyll.EtaleHomotopy.Site.SpectralComparison
public import Nyll.EtaleHomotopy.Site.ResolutionPullback
public import Nyll.EtaleHomotopy.Site.EtaleSpectralSequenceFunctor

/-!
# Pullback of the spectral sequence along a map of simplicial schemes

A map of simplicial schemes gives a morphism of spectral sequences
natural in the sheaf. Its action on the filtered abutments is the
pullback in étale cohomology induced by the exact inverse image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian CategoryTheory.Limits

noncomputable section

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X)

/-- The natural comparison of the two resolutions of the constant sheaf of integers. -/
abbrev integerComparison :
    (integerResolution X).Comparison (integerResolution Y) (inverseImage f) :=
  SimplexResolution.pullbackComparison f (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The inverse image identifies the constant sheaves of integers. -/
def pullbackIntegers :
    (integerResolution Y).obj 0 ≅ (inverseImage f).obj ((integerResolution X).obj 0) :=
  asIso ((integerComparison f).app 0)

/-- Pullback in étale cohomology induced by the exact inverse image functor. -/
def cohomologyPullback (n : ℕ) : cohomology X n ⟶ inverseImage f ⋙ cohomology Y n where
  app F := AddCommGrpCat.ofHom
    (ExactTower.Comparison.transport (pullbackIntegers f).hom F n)
  naturality {_ _} g := ConcreteCategory.hom_ext _ _
    (ExactTower.Comparison.transport_naturality (pullbackIntegers f).hom g n)

/-- Pullback on all pages of the spectral sequence, natural in the sheaf. -/
def etaleSpectralPullback :
    etaleSpectralSequenceFunctor X ⟶ inverseImage f ⋙ etaleSpectralSequenceFunctor Y :=
  (integerComparison f).spectralMap

/-- The first-page map is induced by inverse image on the simplex resolution terms. -/
theorem etaleSpectralPullback_one (F : AbelianSheaf X) (p q : ℕ) :
    (((etaleSpectralPullback f).app F).hom 1).f (p, q) =
      AddCommGrpCat.ofHom
        (ExactTower.Comparison.transport ((integerComparison f).app (p + 1)) F q) :=
  (integerComparison f).spectralMap_one F p q

/-- Pullback on cohomology preserves the abutment filtration. -/
theorem cohomologyPullback_mem (F : AbelianSheaf X) (n p : ℕ) {x : F.H.{u + 1} n}
    (hx : x ∈ etaleFiltration F n p) :
    (cohomologyPullback f n).app F x ∈ etaleFiltration ((inverseImage f).obj F) n p :=
  (integerComparison f).transport_mem F n p hx

/-- The induced map between the graded pieces of the abutment. -/
def etaleGradedPullback (n p : ℕ) :
    etaleGradedFunctor X n p ⟶ inverseImage f ⋙ etaleGradedFunctor Y n p :=
  (integerComparison f).gradedMap n p

/-- Pullback commutes with the comparison of stable pages and graded pieces. -/
theorem etaleConvergence_pullback (F : AbelianSheaf X) (p q : ℕ) (r : ℤ)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (etaleConvergence F p q r hp hq).hom ≫
      (((etaleSpectralPullback f).app F).hom r (by omega)).f (p, q) =
        (etaleGradedPullback f (p + q) p).app F ≫
          (etaleConvergence ((inverseImage f).obj F) p q r hp hq).hom :=
  (integerComparison f).convergence F p q r hp hq

end

end EtaleHomotopy

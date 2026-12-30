/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.RowPullback
public import Nyll.EtaleHomotopy.Bisimplicial.SpectralSequence
public import Nyll.EtaleHomotopy.Site.SpectralComparison

/-!
# Pullback of the row spectral sequence

A morphism of bisimplicial schemes identifies the terms of the
horizontal resolution under inverse image. This gives the morphism
on all pages and preserves the filtration on étale cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.Bisimplicial

open ExactTower.Comparison

-- Reuse the same Ext instance when specializing the comparison to the two étale sites.
attribute [local instance high] abelianSheafHasExt

variable {X Y : Index ⥤ Scheme.{u}} (f : Y ⟶ X)

/-- The horizontal resolution with integer coefficients under base change. -/
abbrev horizontalComparison :
    (horizontalResolution X).Comparison (horizontalResolution Y) (inverseImage f) :=
  rowComparison f (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- Pullback on the cohomology of the bisimplicial étale site. -/
def cohomologyPullback (n : ℕ) : cohomology X n ⟶ inverseImage f ⋙ cohomology Y n :=
  transportCohomology (inverseImage f) ((horizontalComparison f).app 0) n

/-- Pullback `spectralSequenceFunctor X ⟶ inverseImage f ⋙ spectralSequenceFunctor Y`,
natural in the abelian sheaf. -/
def spectralPullback :=
  spectralMap.{u + 1} (horizontalComparison f)

/-- Pullback `graded X n p ⟶ inverseImage f ⋙ graded Y n p` on the associated graded
groups of the abutment. -/
def gradedPullback (n p : ℕ) :=
  gradedMap.{u + 1} (horizontalComparison f) n p

variable (F : AbelianSheaf X)

theorem spectralPullback_one (p q : ℕ) :
    (((spectralPullback f).app F).hom 1).f (p, q) =
      AddCommGrpCat.ofHom (transport ((horizontalComparison f).app (p + 1)) F q) :=
  (horizontalComparison f).spectralMap_one F p q

theorem cohomologyPullback_mem (n p : ℕ) {x : F.H.{u + 1} n}
    (hx : x ∈ filtration F n p) :
    (cohomologyPullback f n).app F x ∈ filtration ((inverseImage f).obj F) n p :=
  (horizontalComparison f).transport_mem F n p hx

/-- On the stable page the map is precisely the graded map induced by pullback. -/
theorem convergence_pullback (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (convergence X p q r hp hq).hom.app F ≫
      (((spectralPullback f).app F).hom r (by omega)).f (p, q) =
        (gradedPullback f (p + q) p).app F ≫
          (convergence Y p q r hp hq).hom.app ((inverseImage f).obj F) :=
  (horizontalComparison f).convergence F p q r hp hq

end EtaleHomotopy.Bisimplicial

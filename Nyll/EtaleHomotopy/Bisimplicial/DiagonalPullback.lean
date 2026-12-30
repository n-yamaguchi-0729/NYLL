/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Diagonal
public import Nyll.EtaleHomotopy.Bisimplicial.SimplicialComparison
public import Nyll.EtaleHomotopy.Bisimplicial.SpectralPullback
public import Nyll.EtaleHomotopy.Site.EtalePullback
public import Nyll.EtaleHomotopy.Site.ReindexConstant
public import Nyll.EtaleHomotopy.Site.ReindexRestriction
public import Nyll.EtaleHomotopy.Site.TransportSquare

/-!
# Naturality of diagonal descent in a bisimplicial scheme

The canonical restriction of Friedlander 2.5 intertwines pullback
in bisimplicial cohomology with the simplicial pullback of 2.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.Bisimplicial

open ExactTower.Comparison

variable {X Y : Index ⥤ Scheme.{u}} (f : Y ⟶ X) (F : AbelianSheaf X)

/-- Restriction to the diagonal of a map of bisimplicial schemes. -/
abbrev diagonalMorphism := Functor.whiskerLeft (Functor.diag _) f

/-- The constant integer sheaf comparison along the diagonal. -/
abbrev diagonalIntegers (X : Index ⥤ Scheme.{u}) :=
  reindexConstant X (Functor.diag _) Ab.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))

theorem diagonalIntegers_pullback :
    (pullbackIntegers (diagonalMorphism f)).hom ≫
        (inverseImage (diagonalMorphism f)).map (diagonalIntegers X).hom ≫
          (reindexPullback f (Functor.diag _)).hom.app ((horizontalResolution X).obj 0) =
      (diagonalIntegers Y).hom ≫ (reindexSheaf Y (Functor.diag _) _).map
        ((horizontalComparison f).app 0) :=
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  (congrArg (· ≫ (inverseImage (diagonalMorphism f)).map (diagonalIntegers X).hom ≫
    (reindexPullback f (Functor.diag _)).hom.app ((horizontalResolution X).obj 0))
      (SimplexResolution.pullbackComparison_zero (diagonalMorphism f) R)).trans
    (reindexConstant_pullback f (Functor.diag _) R)

/-- Diagonal restriction commutes with étale pullback in every degree. -/
@[reassoc]
theorem diagonalCohomologyIso_pullback (n : ℕ) :
    (diagonalCohomologyIso X n).hom.app F ≫
        (EtaleHomotopy.cohomologyPullback (diagonalMorphism f) n).app
          ((reindexSheaf X (Functor.diag _) _).obj F) ≫
        (cohomology (Functor.diag _ ⋙ Y) n).map ((reindexPullback f (Functor.diag _)).hom.app F) =
      (cohomologyPullback f n).app F ≫
        (diagonalCohomologyIso Y n).hom.app ((inverseImage f).obj F) := by
  apply ConcreteCategory.hom_ext
  exact transport_square (F := F) (n := n) (reindexPullback f (Functor.diag _)).hom
    (diagonalIntegers X).hom (pullbackIntegers (diagonalMorphism f)).hom
    ((horizontalComparison f).app 0) (diagonalIntegers Y).hom (diagonalIntegers_pullback f)

end EtaleHomotopy.Bisimplicial

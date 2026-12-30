/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.SpectralPullback
public import Nyll.EtaleHomotopy.Site.SitePullbackComposition
public import Nyll.EtaleHomotopy.Site.TransportComposition

/-!
# Functoriality in the bisimplicial scheme

Identities and composites on every page are determined by those of the
underlying systems of chains. The same argument at the augmentation
gives these laws on the filtered abutment.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.Bisimplicial

open ExactTower.Comparison SimplexResolution

variable {X Y Z : Index ⥤ Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (F : AbelianSheaf X)

theorem horizontalComparison_id (X : Index ⥤ Scheme.{u}) (n : ℕ) :
    (horizontalComparison (𝟙 X)).app n ≫
        (sitePullbackId Ab.{u + 1} X).hom.app ((horizontalResolution X).obj n) = 𝟙 _ :=
  sheafOfSystemPullback_id_app _ X
    (horizontal.obj (system (AddCommGrpCat.of (ULift.{u + 1} ℤ)) n))

theorem horizontalComparison_comp (n : ℕ) :
    (horizontalComparison (g ≫ f)).app n ≫
        (sitePullbackComp f g Ab.{u + 1}).hom.app ((horizontalResolution X).obj n) =
      (horizontalComparison g).app n ≫ (inverseImage g).map ((horizontalComparison f).app n) :=
  sheafOfSystemPullback_comp_app f g _
    (horizontal.obj (system (AddCommGrpCat.of (ULift.{u + 1} ℤ)) n))

@[reassoc]
theorem cohomologyPullback_id (n : ℕ) :
    (cohomologyPullback (𝟙 X) n).app F ≫
      (cohomology X n).map ((sitePullbackId Ab.{u + 1} X).hom.app F) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  exact transport_id (sitePullbackId Ab.{u + 1} X).hom
    ((horizontalComparison (𝟙 X)).app 0) (horizontalComparison_id X 0)

@[reassoc]
theorem cohomologyPullback_comp (n : ℕ) :
    (cohomologyPullback (g ≫ f) n).app F ≫
        (cohomology Z n).map ((sitePullbackComp f g Ab.{u + 1}).hom.app F) =
      (cohomologyPullback f n).app F ≫ (cohomologyPullback g n).app ((inverseImage f).obj F) := by
  apply ConcreteCategory.hom_ext
  exact transport_comp (sitePullbackComp f g Ab.{u + 1}).hom ((horizontalComparison f).app 0)
    ((horizontalComparison g).app 0) ((horizontalComparison (g ≫ f)).app 0)
    (horizontalComparison_comp f g 0)

@[reassoc]
theorem spectralPullback_id :
    (spectralPullback (𝟙 X)).app F ≫
      (spectralSequenceFunctor X).map ((sitePullbackId Ab.{u + 1} X).hom.app F) = 𝟙 _ := by
  apply ((horizontalResolution X).extCouple F).firstQuadrant.hom_ext
  intro p q
  apply ConcreteCategory.hom_ext
  exact transport_id (sitePullbackId Ab.{u + 1} X).hom
    ((horizontalComparison (𝟙 X)).app (p + 1)) (horizontalComparison_id X (p + 1))

@[reassoc]
theorem spectralPullback_comp :
    (spectralPullback (g ≫ f)).app F ≫
        (spectralSequenceFunctor Z).map ((sitePullbackComp f g Ab.{u + 1}).hom.app F) =
      (spectralPullback f).app F ≫ (spectralPullback g).app ((inverseImage f).obj F) := by
  apply ((horizontalResolution X).extCouple F).firstQuadrant.hom_ext
  intro p q
  apply ConcreteCategory.hom_ext
  exact transport_comp (sitePullbackComp f g Ab.{u + 1}).hom
    ((horizontalComparison f).app (p + 1)) ((horizontalComparison g).app (p + 1))
    ((horizontalComparison (g ≫ f)).app (p + 1)) (horizontalComparison_comp f g (p + 1))

end EtaleHomotopy.Bisimplicial

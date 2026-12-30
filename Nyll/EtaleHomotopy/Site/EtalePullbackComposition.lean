/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.EtalePullback
public import Nyll.EtaleHomotopy.Site.SitePullbackComposition
public import Nyll.EtaleHomotopy.Site.TransportComposition

/-!
# Identity and composition for pullback in étale cohomology

We establish the identity and composition laws for the comparison
of simplex resolutions. They induce the corresponding laws on the
spectral sequences of Friedlander, Proposition 2.4, and on their
abutments, with the canonical identifications of inverse image sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y Z : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)

namespace SimplexResolution

private theorem comparison_id {A : Type*} [Category* A] {T V : A}
    {M : A ⥤ A} (α : M ⟶ 𝟭 _) (φ : T ⟶ M.obj T) (h : φ ≫ α.app T = 𝟙 T) (e : T ≅ V) :
    (e.inv ≫ φ ≫ M.map e.hom) ≫ α.app V = 𝟙 V := by
  rw [Category.assoc, Category.assoc, α.naturality, ← Category.assoc φ, h,
    Category.id_comp, Functor.id_map, Iso.inv_hom_id]

private theorem comparison_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {T V : A} {T' V' : B} {T'' V'' : C} {L : A ⥤ B} {G : B ⥤ C} {M : A ⥤ C}
    (α : M ⟶ L ⋙ G) (φ : T' ⟶ L.obj T) (ψ : T'' ⟶ G.obj T') (χ : T'' ⟶ M.obj T)
    (h : χ ≫ α.app T = ψ ≫ G.map φ) (e : T ≅ V) (e' : T' ≅ V') (e'' : T'' ≅ V'') :
    (e''.inv ≫ χ ≫ M.map e.hom) ≫ α.app V =
      (e''.inv ≫ ψ ≫ G.map e'.hom) ≫ G.map (e'.inv ≫ φ ≫ L.map e.hom) := by
  rw [Category.assoc, Category.assoc, α.naturality, ← Category.assoc χ, h, Category.assoc,
    Functor.comp_map, Category.assoc, Category.assoc, ← G.map_comp e'.hom, Iso.hom_inv_id_assoc,
    G.map_comp]

variable (R : Ab.{u + 1}) (n : ℕ)

/-- Pullback by the identity acts by the identity on each resolution term. -/
@[reassoc]
theorem pullbackComparison_id (X : SimplicialObject Scheme.{u}) :
    (pullbackComparison (𝟙 X) R).app n ≫
      (sitePullbackId Ab.{u + 1} X).hom.app ((sheafTower X R).obj n) = 𝟙 _ :=
  comparison_id (sitePullbackId Ab.{u + 1} X).hom _
    (sheafOfSystemPullback_id_app Ab.{u + 1} X (system R n)) (systemSheafIso X R n)

/-- The simplex resolution comparison respects the inverse image composition constraint. -/
@[reassoc]
theorem pullbackComparison_comp :
    (pullbackComparison (g ≫ f) R).app n ≫
        (sitePullbackComp f g Ab.{u + 1}).hom.app ((sheafTower X R).obj n) =
      (pullbackComparison g R).app n ≫
        (inverseImage g).map ((pullbackComparison f R).app n) :=
  comparison_comp (sitePullbackComp f g Ab.{u + 1}).hom _ _ _
    (sheafOfSystemPullback_comp_app f g Ab.{u + 1} (system R n))
    (systemSheafIso X R n) (systemSheafIso Y R n) (systemSheafIso Z R n)

end SimplexResolution

open ExactTower.Comparison

variable (F : AbelianSheaf X)

/-- The identity law for pullback in étale cohomology. -/
@[reassoc]
theorem cohomologyPullback_id (n : ℕ) :
    (cohomologyPullback (𝟙 X) n).app F ≫
      (cohomology X n).map ((sitePullbackId Ab.{u + 1} X).hom.app F) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  exact transport_id (sitePullbackId Ab.{u + 1} X).hom (pullbackIntegers (𝟙 X)).hom
    (SimplexResolution.pullbackComparison_id _ 0 X)

/-- The composition law for pullback in étale cohomology. -/
@[reassoc]
theorem cohomologyPullback_comp (n : ℕ) :
    (cohomologyPullback (g ≫ f) n).app F ≫
        (cohomology Z n).map ((sitePullbackComp f g Ab.{u + 1}).hom.app F) =
      (cohomologyPullback f n).app F ≫ (cohomologyPullback g n).app ((inverseImage f).obj F) := by
  apply ConcreteCategory.hom_ext
  exact transport_comp (sitePullbackComp f g Ab.{u + 1}).hom (pullbackIntegers f).hom
    (pullbackIntegers g).hom (pullbackIntegers (g ≫ f)).hom
    (SimplexResolution.pullbackComparison_comp f g _ 0)

/-- The identity law for the pullback of spectral sequences on all pages. -/
@[reassoc]
theorem etaleSpectralPullback_id :
    (etaleSpectralPullback (𝟙 X)).app F ≫
      (etaleSpectralSequenceFunctor X).map ((sitePullbackId Ab.{u + 1} X).hom.app F) = 𝟙 _ := by
  apply ((integerResolution X).extCouple F).firstQuadrant.hom_ext
  intro p q
  apply ConcreteCategory.hom_ext
  exact transport_id (sitePullbackId Ab.{u + 1} X).hom ((integerComparison (𝟙 X)).app (p + 1))
    (SimplexResolution.pullbackComparison_id _ (p + 1) X)

/-- The composition law for the pullback of spectral sequences on all pages. -/
@[reassoc]
theorem etaleSpectralPullback_comp :
    (etaleSpectralPullback (g ≫ f)).app F ≫
        (etaleSpectralSequenceFunctor Z).map ((sitePullbackComp f g Ab.{u + 1}).hom.app F) =
      (etaleSpectralPullback f).app F ≫
        (etaleSpectralPullback g).app ((inverseImage f).obj F) := by
  apply ((integerResolution X).extCouple F).firstQuadrant.hom_ext
  intro p q
  apply ConcreteCategory.hom_ext
  exact transport_comp (sitePullbackComp f g Ab.{u + 1}).hom ((integerComparison f).app (p + 1))
    ((integerComparison g).app (p + 1)) ((integerComparison (g ≫ f)).app (p + 1))
    (SimplexResolution.pullbackComparison_comp f g _ (p + 1))

end EtaleHomotopy

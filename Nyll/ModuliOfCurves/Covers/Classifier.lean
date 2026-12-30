/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Fppf
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalPropertyUniqueness

/-!
# Morphisms into the fppf stack of finite étale schemes

The category of fibred functors into FÉt uses the morphisms of Tag 02ZG,
natural transformations over identities. It records all maps of covers.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}

local notation "FÉt" => finiteEtaleProjection B S hS

variable {X Y : Cover (r ⋙ BigFppfOver.toScheme B S hS)}

/-- The based functor of a cartesian cover, with its cartesian property. -/
def classified (X : Cover (r ⋙ BigFppfOver.toScheme B S hS)) : Functor.FibredMor r FÉt :=
  ⟨X.classifier, X.classifier_fibred⟩

/-- A morphism of covers acts on the total objects of the site. -/
def siteComponent (f : X ⟶ Y) (d : D) : X.siteTotal d ⟶ Y.siteTotal d :=
  Over.homMk (show B.obj (X.contains d) ⟶ B.obj (Y.contains d) from ⟨f.map.app d⟩) (by
    change _ ≫ Y.siteHom d ≫ (r.obj d).hom = X.siteHom d ≫ (r.obj d).hom
    rw [← Category.assoc]
    exact congrArg (· ≫ (r.obj d).hom) (ObjectProperty.hom_ext _ (f.over d)))

theorem siteComponent_over (f : X ⟶ Y) (d : D) :
    siteComponent f d ≫ Y.siteProjection d = X.siteProjection d :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ (f.over d))

/-- The corresponding morphism of the finite étale arrows on each test. -/
def square (f : X ⟶ Y) (d : D) : X.classifier.obj d ⟶ Y.classifier.obj d :=
  MorphismProperty.Arrow.homMk (siteComponent f d) (𝟙 (r.obj d))
    ((siteComponent_over f d).trans (Category.comp_id _).symm)

/-- The square over each identity defines a based natural transformation. -/
def classifyMap (f : X ⟶ Y) : X.classified ⟶ Y.classified :=
  { trans :=
      { app := square f
        naturality := fun _ _ a => MorphismProperty.Arrow.Hom.ext
          (Over.OverMorphism.ext (ObjectProperty.hom_ext _ (f.map.naturality a)))
          ((Category.comp_id (r.map a)).trans (Category.id_comp _).symm) }
    isHomLift := fun d => finiteEtaleProjection_isHomLift B S hS (square f d) }

/-- Classification is functorial in the cover. -/
def classify (r : D ⥤ BigFppfOver B S hS) :
    Cover (r ⋙ BigFppfOver.toScheme B S hS) ⥤ Functor.FibredMor r FÉt where
  obj X := X.classified
  map f := classifyMap f
  map_id _ := rfl
  map_comp _ _ := by
    apply Functor.FibredMor.Hom.ext'
    apply NatTrans.ext
    funext d
    exact MorphismProperty.Arrow.Hom.ext rfl (Category.id_comp (𝟙 (r.obj d))).symm

variable (t : X.classified ⟶ Y.classified)

/-- The component in FÉt of a based natural transformation. -/
abbrev component (d : D) : X.classifier.obj d ⟶ Y.classifier.obj d :=
  t.trans.app d

theorem component_right (d : D) : (component t d).right = 𝟙 (r.obj d) :=
  (@IsHomLift.eq_of_isHomLift _ _ _ _ (finiteEtaleProjection B S hS)
    (X.classifier.obj d) (Y.classifier.obj d) (𝟙 (r.obj d)) (component t d)
    (t.isHomLift d)).symm

/-- Recover the morphism of cartesian covers from its based components. -/
def readMap : X ⟶ Y where
  map :=
    { app := fun d => (component t d).left.left.hom
      naturality := fun d e a => congrArg
        (fun f : X.classifier.obj d ⟶ Y.classifier.obj e => f.left.left.hom)
        (t.trans.naturality a) }
  over d := by
    have h : (component t d).left ≫ Y.siteProjection d =
        X.siteProjection d ≫ (component t d).right :=
      MorphismProperty.Arrow.w (component t d)
    rw [component_right] at h
    exact congrArg (fun a : X.siteTotal d ⟶ r.obj d => a.left.hom)
      (h.trans (Category.comp_id (X.siteProjection d)))

/-- The classifier is fully faithful on maps, including noninvertible ones. -/
def classifyFullyFaithful (r : D ⥤ BigFppfOver B S hS) : (classify r).FullyFaithful where
  preimage := fun {X Y} f => readMap (X := X) (Y := Y) f
  preimage_map _ := rfl
  map_preimage := by
    intro X Y f
    apply Functor.FibredMor.Hom.ext'
    apply NatTrans.ext
    funext d
    exact MorphismProperty.Arrow.Hom.ext rfl (component_right (X := X) (Y := Y) f d).symm

end Nyll.ModuliOfCurves.Cover

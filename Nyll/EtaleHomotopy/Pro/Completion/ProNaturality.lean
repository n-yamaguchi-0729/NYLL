/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.ProDiagram
public import Nyll.EtaleHomotopy.Pro.Levelwise

/-!
# Naturality of the product-index construction

Natural transformations of towers act stagewise on both indices.
Applying a functor before or after extending a tower commutes with
the extension. These compatibilities identify the concrete coskeleton
diagram with its image on localized pro-objects.
-/

@[expose] public section

open CategoryTheory

universe w t v u v' u' v'' u''

namespace EtaleHomotopy.Pro.Tower

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] {J : Type} [SmallCategory J] [IsCofiltered J]
  {F G : C ⥤ J ⥤ D}

/-- The product diagram is functorial in the tower. -/
def diagrams (X : Pro.{w, t} C) : (C ⥤ J ⥤ D) ⥤ J × X.I ⥤ D :=
  (Functor.whiskeringLeft _ _ _).obj X.diagram ⋙ flipFunctor _ _ _ ⋙ Functor.uncurry

/-- A map of towers induces a natural transformation on pro-objects. -/
def transform (α : F ⟶ G) : extend.{w, t} F ⟶ extend G where
  app X := (Pro.ofFunctor _ _).map ((diagrams X).map α)
  naturality {X Y} f := by
    refine Pro.hom_ext fun ⟨j, i⟩ ↦ ?_
    change (obj F X).post ((α.app (Y.diagram.obj i)).app j) (applyTo F X j (f.app i)) =
      ((Pro.ofFunctor _ _).map ((diagrams X).map α)).pull (applyTo G X j (f.app i))
    obtain ⟨k, a, ha⟩ := Pro.Hom.exists_stage f i
    rw [← ha]
    exact congrArg ((obj F X).stage (j, k)) (NatTrans.congr_app (α.naturality a) j)

/-- Extension of towers is functorial on natural transformations. -/
def extensionFunctor : (C ⥤ J ⥤ D) ⥤ Pro.{w, t} C ⥤ Pro.{w, t} D where
  obj := extend
  map := transform
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Precomposition on the source category commutes with extension. -/
theorem extend_pre (H : E ⥤ C) (F : C ⥤ J ⥤ D) :
    extend.{w, t} (H ⋙ F) = Pro.map H ⋙ extend F := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  refine Pro.hom_ext fun ⟨j, i⟩ ↦ ?_
  change applyTo (H ⋙ F) X j (f.app i) =
    applyTo F ((Pro.map H).obj X) j (Pro.mapTo H X (f.app i))
  obtain ⟨k, a, ha⟩ := Pro.Hom.exists_stage f i
  rw [← ha]
  rfl

/-- Postcomposition on stages agrees with applying a functor to the product diagram. -/
def postDiagramIso (F : C ⥤ J ⥤ D) (H : D ⥤ E) (X : Pro.{w, t} C) :
    (diagrams X).obj (F ⋙ (Functor.whiskeringRight _ _ _).obj H) ≅
      (diagrams X).obj F ⋙ H :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro i j a
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (H.map_comp ((F.obj (X.diagram.obj i.2)).map a.1)
      ((F.map (X.diagram.map a.2)).app j.1)).symm)

/-- Postcomposition of the tower at each stage commutes with extension. -/
def extendPost (F : C ⥤ J ⥤ D) (H : D ⥤ E) :
    extend.{w, t} (F ⋙ (Functor.whiskeringRight _ _ _).obj H) ≅ extend F ⋙ Pro.map H :=
  NatIso.ofComponents (fun X ↦ Pro.ofIso (postDiagramIso F H X)) (by
    intro X Y f
    refine Pro.hom_ext fun ⟨j, i⟩ ↦ ?_
    let K := F ⋙ (Functor.whiskeringRight _ _ _).obj H
    change (obj K X).post (𝟙 _) (applyTo K X j (f.app i)) =
      (Pro.ofIso (postDiagramIso F H X)).hom.pull
        (Pro.mapTo H (obj F X) (applyTo F X j (f.app i)))
    obtain ⟨k, a, ha⟩ := Pro.Hom.exists_stage f i
    rw [post_id, ← ha]
    exact congrArg ((obj K X).stage (j, k)) (Category.id_comp (H.map ((F.map a).app j))).symm)

end EtaleHomotopy.Pro.Tower

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.ProDiagram
public import Nyll.EtaleHomotopy.Pro.NaturalTransformation

/-!
# The pro-object of a tower as a limit

The product-indexed object is the limit in the pro-category of the
pro-objects at each tower stage. The projection formulas work directly
on the original indexing systems.
-/

@[expose] public section

open CategoryTheory

universe w t v u v' u'

namespace EtaleHomotopy.Pro.Tower

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : Type} [SmallCategory J] [IsCofiltered J] (F : C ⥤ J ⥤ D)
  (X : Pro.{w, t} C)

/-- Project a product-indexed tower to one of its levels. -/
def project (j : J) : obj F X ⟶ (Pro.map (F.flip.obj j)).obj X where
  app i := (obj F X).stage (j, i) (𝟙 _)
  naturality {i k} a := by
    have e : (obj F X).diagram.map (Prod.mkHom (𝟙 j) a) =
        (F.map (X.diagram.map a)).app j := by
      erw [obj_map, (F.obj (X.diagram.obj i)).map_id, Category.id_comp]
    change (obj F X).stage (j, i) (𝟙 _ ≫ (F.map (X.diagram.map a)).app j) = _
    erw [Category.id_comp, ← e, ← Category.comp_id ((obj F X).diagram.map _),
      stage_refine]
    rfl

variable {Z : Pro.{w, t} D}

theorem comp_project_app (g : Z ⟶ obj F X) (j : J) (i : X.I) :
    (g ≫ project F X j).app i = g.app (j, i) := Z.post_id _

/-- A map to the tower is determined by the maps to all levels. -/
theorem project_ext {g h : Z ⟶ obj F X}
    (e : ∀ j, g ≫ project F X j = h ≫ project F X j) : g = h := by
  refine Pro.hom_ext fun ⟨j, i⟩ ↦ ?_
  rw [← comp_project_app F X g, ← comp_project_app F X h, e j]

/-- The projections commute with the transition maps. -/
@[reassoc]
theorem project_transition {j k : J} (a : j ⟶ k) :
    project F X j ≫ (mapNatTrans (F.flip.map a)).app X = project F X k := by
  refine Pro.hom_ext fun i ↦ ?_
  have e : (obj F X).diagram.map (Prod.mkHom a (𝟙 i)) =
      (F.obj (X.diagram.obj i)).map a := by
    erw [obj_map, X.diagram.map_id, F.map_id, NatTrans.id_app, Category.comp_id]
  change (obj F X).stage (j, i) (𝟙 _ ≫ (F.obj (X.diagram.obj i)).map a) = _
  erw [Category.id_comp, ← e, ← Category.comp_id ((obj F X).diagram.map _),
    stage_refine]
  rfl

variable (g : ∀ j, Z ⟶ (Pro.map (F.flip.obj j)).obj X)
  (e : ∀ {j k : J} (a : j ⟶ k), g j ≫ (mapNatTrans (F.flip.map a)).app X = g k)

/-- Assemble compatible level maps. -/
def lift (e : ∀ {j k : J} (a : j ⟶ k), g j ≫ (mapNatTrans (F.flip.map a)).app X = g k) :
    Z ⟶ obj F X where
  app p := (g p.1).app p.2
  naturality {p q} a := by
    have h := congrArg (fun l : Z ⟶ (Pro.map (F.flip.obj q.1)).obj X ↦ l.app p.2) (e a.1)
    change Z.post ((F.obj (X.diagram.obj p.2)).map a.1) ((g p.1).app p.2) =
      (g q.1).app p.2 at h
    change Z.post ((F.obj (X.diagram.obj p.2)).map a.1 ≫
      (F.map (X.diagram.map a.2)).app q.1) ((g p.1).app p.2) = (g q.1).app q.2
    erw [post_comp, h]
    exact (g q.1).naturality a.2

@[reassoc]
theorem lift_project (j : J) : lift F X g e ≫ project F X j = g j :=
  Pro.hom_ext fun i ↦ comp_project_app F X _ j i

end EtaleHomotopy.Pro.Tower

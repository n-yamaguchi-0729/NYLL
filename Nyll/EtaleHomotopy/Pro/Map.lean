/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.MapHom
public import Nyll.EtaleHomotopy.Pro.Strict

/-!
# Functoriality of pro-categories

Every functor induces a functor on pro-categories. This construction
preserves the identity and composition, and sends a strict map to the
strict map with the same index functor and transformed components.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u v' u' v'' u''

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

/-- The functor induced on pro-categories by a functor of base categories. -/
def map (F : C ⥤ D) : Pro.{w, t} C ⥤ Pro.{w, t} D where
  obj := mapObj F
  map f := mapHom F f
  map_id := mapHom_id F
  map_comp f g := mapHom_comp F f g

/-- The inverse system of an image is obtained by postcomposition. -/
theorem map_obj_diagram (F : C ⥤ D) (X : Pro.{w, t} C) :
    ((map F).obj X).diagram = X.diagram ⋙ F := rfl

/-- Image of a pro-morphism at one target stage. -/
theorem map_map_app (F : C ⥤ D) {X Y : Pro.{w, t} C} (f : X ⟶ Y) (j : Y.I) :
    ((map F).map f).app j = mapTo F X (f.app j) := rfl

/-- A functor applied to a strict map acts on the diagram transformation. -/
theorem map_strict (F : C ⥤ D) {X Y : Pro.{w, t} C}
    (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram) :
    (map F).map (strict a φ : X ⟶ Y) =
      strict (X := (map F).obj X) (Y := (map F).obj Y) a (Functor.whiskerRight φ F) := rfl

/-- Applying the identity functor to a class does not change it. -/
@[simp]
theorem mapTo_id (X : Pro.{w, t} C) {T : C} (x : X.To T) : mapTo (𝟭 C) X x = x := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rfl

/-- Applying a composite to a class can be done in two steps. -/
theorem mapTo_comp (F : C ⥤ D) (G : D ⥤ E) (X : Pro.{w, t} C) {T : C} (x : X.To T) :
    mapTo (F ⋙ G) X x = mapTo G (mapObj F X) (mapTo F X x) := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rfl

/-- The identity functor induces the identity on the pro-category. -/
@[simp]
theorem map_id : map (𝟭 C) = 𝟭 (Pro.{w, t} C) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
  exact heq_of_eq (show (map (𝟭 C)).map f = f from
    hom_ext fun j ↦ mapTo_id X (f.app j))

/-- Prolongation of functors respects composition. -/
theorem map_comp (F : C ⥤ D) (G : D ⥤ E) :
    map.{w, t} (F ⋙ G) = map F ⋙ map G := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
  exact heq_of_eq (show (map (F ⋙ G)).map f = (map G).map ((map F).map f) from
    hom_ext fun j ↦ mapTo_comp F G X (f.app j))

end EtaleHomotopy.Pro

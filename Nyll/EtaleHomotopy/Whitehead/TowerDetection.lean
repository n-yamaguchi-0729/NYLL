/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.TowerLimit

/-!
# Detecting isomorphisms on a tower of pro-objects

The inverses on the individual levels automatically commute with all
transitions. This applies to a pro-morphism with no strict presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t v u v' u'

namespace EtaleHomotopy.Pro.Tower

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : Type} [SmallCategory J] [IsCofiltered J] (F : C ⥤ J ⥤ D)
  {X Y : Pro.{w, t} C} (f : X ⟶ Y)

/-- Projection from a tower is natural in the pro-object. -/
@[reassoc]
theorem map_project (j : J) :
    map F f ≫ project F Y j = project F X j ≫ (Pro.map (F.flip.obj j)).map f := by
  refine Pro.hom_ext fun i ↦ ?_
  erw [comp_project_app]
  change applyTo F X j (f.app i) = (project F X j).pull (mapTo (F.flip.obj j) X (f.app i))
  obtain ⟨k, a, h⟩ := f.exists_stage i
  rw [← h]
  change (obj F X).stage (j, k) ((F.map a).app j) =
    (obj F X).stage (j, k) (𝟙 _ ≫ (F.map a).app j)
  erw [Category.id_comp]

/-- Levelwise isomorphisms of pro-objects induce an isomorphism on the tower. -/
theorem isIso_map_of_levels (h : ∀ j : J, IsIso ((Pro.map (F.flip.obj j)).map f)) :
    IsIso (map F f) := by
  let g := fun j ↦ project F Y j ≫ inv ((Pro.map (F.flip.obj j)).map f)
  have e : ∀ {j k : J} (a : j ⟶ k), g j ≫ (mapNatTrans (F.flip.map a)).app X = g k := by
    intro j k a
    dsimp only [g]
    rw [← cancel_mono ((Pro.map (F.flip.obj k)).map f), Category.assoc, Category.assoc,
      ← (mapNatTrans (F.flip.map a)).naturality, IsIso.inv_hom_id_assoc,
      project_transition, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨lift F X g e, project_ext F X fun j ↦ ?_, project_ext F Y fun j ↦ ?_⟩
  · rw [Category.assoc, lift_project, Category.id_comp]
    dsimp only [g]
    rw [map_project_assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, map_project, lift_project_assoc, Category.id_comp]
    dsimp only [g]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end EtaleHomotopy.Pro.Tower

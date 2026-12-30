/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.Class
public import Nyll.EtaleHomotopy.Pro.Strict

/-!
# Functoriality of continuous extension

The filtered colimit construction is contravariantly functorial on all
pro-morphisms. For a strict map its action on a class is given by the
specified comparison at the stage of the representative.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, w} D] (F : Cᵒᵖ ⥤ D)

variable {X Y Z : Pro.{w, t} C}

/-- The cocone induced by a pro-morphism on the values of the functor. -/
noncomputable def extendCocone (f : X ⟶ Y) : Cocone (Y.diagram.op ⋙ F) where
  pt := extendObj F X
  ι :=
    { app := fun j ↦ extendClass F X (f.app j.unop)
      naturality := fun {_ k} a ↦ by
        change F.map (Y.diagram.map a.unop).op ≫ extendClass F X (f.app k.unop) =
          extendClass F X _ ≫ 𝟙 _
        rw [← extendClass_post, f.naturality, Category.comp_id] }

/-- Pullback on filtered colimits along a pro-morphism. -/
noncomputable def extendMap (f : X ⟶ Y) : extendObj F Y ⟶ extendObj F X :=
  colimit.desc (Y.diagram.op ⋙ F) (extendCocone F f)

/-- On a stage of the target use the corresponding component of the
pro-morphism to compute the pullback. -/
@[reassoc (attr := simp)]
theorem extendι_map (f : X ⟶ Y) (j : Y.I) :
    extendι F Y j ≫ extendMap F f = extendClass F X (f.app j) :=
  colimit.ι_desc (extendCocone F f) (op j)

/-- Pullback along a strict map on each stage. -/
theorem extendι_strict (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram) (j : Y.I) :
    extendι F Y j ≫ extendMap F (strict a φ : X ⟶ Y) =
      F.map (φ.app j).op ≫ extendι F X (a.obj j) :=
  extendι_map F _ j

/-- Pullback along a class followed by pullback along a pro-morphism. -/
@[reassoc]
theorem extendClass_map (f : X ⟶ Y) {T : C} (x : Y.To T) :
    extendClass F Y x ≫ extendMap F f = extendClass F X (f.pull x) := by
  obtain ⟨j, a, rfl⟩ := Y.exists_stage x
  rw [extendClass_stage, Category.assoc, extendι_map, Hom.pull_stage, extendClass_post]

/-- Pullback along the identity. -/
@[simp]
theorem extendMap_id (X : Pro.{w, t} C) : extendMap F (𝟙 X) = 𝟙 _ := by
  refine extend_hom_ext F X fun i ↦ ?_
  rw [extendι_map, id_app, extendClass_id, Category.comp_id]

/-- Pullback along a composite is the reverse composite. -/
theorem extendMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    extendMap F (f ≫ g) = extendMap F g ≫ extendMap F f := by
  refine extend_hom_ext F Z fun k ↦ ?_
  rw [extendι_map, comp_app, extendι_map_assoc, extendClass_map]

/-- Continuous contravariant extension of a functor by filtered colimits. -/
noncomputable def extend : (Pro.{w, t} C)ᵒᵖ ⥤ D where
  obj X := extendObj F X.unop
  map f := extendMap F f.unop
  map_id X := extendMap_id F X.unop
  map_comp f g := extendMap_comp F g.unop f.unop

/-- Every pro-isomorphism induces an isomorphism on the filtered colimits. -/
instance (f : X ⟶ Y) [IsIso f] : IsIso (extendMap F f) :=
  inferInstanceAs (IsIso ((extend F).map f.op))

end EtaleHomotopy.Pro

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category
public import Mathlib.CategoryTheory.Limits.Filtered

/-!
# Extending contravariant functors by filtered colimits

At a pro-object, take the filtered colimit of the values of the
given functor on its stages. Pullback to the colimit is well defined
for any class of maps to an object.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, w} D] (F : Cᵒᵖ ⥤ D)

variable (X : Pro.{w, t} C) {S T : C}

/-- The value at an inverse system of the continuous extension of a
contravariant functor. -/
noncomputable def extendObj : D := colimit (X.diagram.op ⋙ F)

/-- The structure map to the colimit from a given stage. -/
noncomputable def extendι (i : X.I) : F.obj (op (X.diagram.obj i)) ⟶ extendObj F X :=
  colimit.ι (X.diagram.op ⋙ F) (op i)

/-- The structure maps are compatible with refinements. -/
@[reassoc (attr := simp)]
theorem extendι_naturality {i j : X.I} (a : i ⟶ j) :
    F.map (X.diagram.map a).op ≫ extendι F X i = extendι F X j :=
  colimit.w (X.diagram.op ⋙ F) a.op

/-- Maps out of the extension are determined by their effects on all stages. -/
theorem extend_hom_ext {V : D} {f g : extendObj F X ⟶ V}
    (h : ∀ i, extendι F X i ≫ f = extendι F X i ≫ g) : f = g :=
  colimit.hom_ext (F := X.diagram.op ⋙ F) (fun j ↦ h j.unop)

/-- Pullback along a class of maps to a fixed target object. -/
noncomputable def extendClass : X.To T → (F.obj (op T) ⟶ extendObj F X) :=
  X.desc (fun i f ↦ F.map f.op ≫ extendι F X i) fun a f ↦ by
    rw [op_comp, F.map_comp, Category.assoc, extendι_naturality]

/-- Pullback along a stage map is ordinary pullback followed by inclusion. -/
@[simp]
theorem extendClass_stage (i : X.I) (a : X.diagram.obj i ⟶ T) :
    extendClass F X (X.stage i a) = F.map a.op ≫ extendι F X i := rfl

/-- Pullback along a projection is the structure map. -/
@[simp]
theorem extendClass_id (i : X.I) :
    extendClass F X (X.stage i (𝟙 _)) = extendι F X i := by
  rw [extendClass_stage, op_id, F.map_id, Category.id_comp]

/-- Pullback along a class is contravariantly compatible with
postcomposition by a map of ordinary objects. -/
theorem extendClass_post (a : S ⟶ T) (x : X.To S) :
    extendClass F X (X.post a x) = F.map a.op ≫ extendClass F X x := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rw [post_stage, extendClass_stage, extendClass_stage, op_comp, F.map_comp, Category.assoc]

end EtaleHomotopy.Pro

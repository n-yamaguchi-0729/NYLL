/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Stage

/-!
# Postcomposition for maps to objects

The colimits of the hom sets form a covariant functor of the target.
The action of this functor is computed on representatives at each stage.
-/

@[expose] public section

open CategoryTheory Opposite

universe w t v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X : Pro.{w, t} C) {T U V : C}

/-- Postcompose a class of maps with a morphism in the original category. -/
def post (f : T ⟶ U) : X.To T → X.To U :=
  X.desc (fun i g ↦ X.stage i (g ≫ f)) fun a g ↦ by
    rw [Category.assoc, stage_refine]

/-- Postcomposition is represented by ordinary composition. -/
@[simp]
theorem post_stage (f : T ⟶ U) (i : X.I) (g : X.diagram.obj i ⟶ T) :
    X.post f (X.stage i g) = X.stage i (g ≫ f) := rfl

/-- Postcomposition by the identity acts trivially. -/
@[simp]
theorem post_id (x : X.To T) : X.post (𝟙 T) x = x := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rw [post_stage, Category.comp_id]

/-- Postcomposition respects composition in the original category. -/
theorem post_comp (f : T ⟶ U) (g : U ⟶ V) (x : X.To T) :
    X.post (f ≫ g) x = X.post g (X.post f x) := by
  obtain ⟨i, h, rfl⟩ := X.exists_stage x
  rw [post_stage, post_stage, post_stage, Category.assoc]

/-- The functor assigning to an object the set of maps from the
given pro-object into it. -/
def toFunctor : C ⥤ Type (max w v) where
  obj := X.To
  map f := TypeCat.ofHom (X.post f)
  map_id _ := ConcreteCategory.hom_ext _ _ (X.post_id)
  map_comp f g := ConcreteCategory.hom_ext _ _ (X.post_comp f g)

/-- The action of the functor is postcomposition. -/
theorem toFunctor_map_apply (f : T ⟶ U) (x : X.To T) :
    X.toFunctor.map f x = X.post f x := rfl

end EtaleHomotopy.Pro

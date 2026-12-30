/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Classes

/-!
# Lifting morphisms to pro-objects in a slice

An arbitrary pro-morphism respecting the base lifts uniquely. We use
this for restriction of pro-morphisms to the indices over a specified
stage of the target.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C]

variable {S : C} {U V : Pro.{w, t} (Over S)}

/-- Forgetting the base of a pro-morphism preserves the structure classes. -/
theorem pull_structureClass (f : U ⟶ V) :
    ((map (Over.forget S)).map f).pull (structureClass V) = structureClass U := by
  let j := (IsCofiltered.nonempty (C := V.I)).some
  rw [structureClass_eq V j]
  exact mapTo_over U (f.app j)

/-- The underlying pro-morphism determines a map in the slice. -/
theorem map_injective :
    Function.Injective (fun f : U ⟶ V ↦ (map (Over.forget S)).map f) := by
  intro f g h
  refine hom_ext fun j ↦ mapTo_injective U (V.diagram.obj j) ?_
  exact congrArg (fun a : underlying U ⟶ underlying V ↦ a.app j) h

variable (f : underlying U ⟶ underlying V)

/-- The compatibility over the base holds at each target stage. -/
theorem component_over (j : V.I) (h : f.pull (structureClass V) = structureClass U) :
    (underlying U).post (V.diagram.obj j).hom (f.app j) = structureClass U := by
  rw [structureClass_eq V j] at h
  exact h

/-- Lift a compatible map to the pro-category of the slice. -/
noncomputable def lift (h : f.pull (structureClass V) = structureClass U) : U ⟶ V := by
  choose val hv using fun (j : V.I) ↦ exists_mapTo U (f.app j) (component_over f j h)
  refine ⟨val, fun {i j} a ↦ mapTo_injective U _ ?_⟩
  erw [mapTo_post, hv, hv]
  exact f.naturality a

/-- The lifted map has the prescribed underlying morphism. -/
@[simp]
theorem map_lift (h : f.pull (structureClass V) = structureClass U) :
    (map (Over.forget S)).map (lift f h) = f := by
  refine hom_ext fun (j : V.I) ↦ ?_
  exact (exists_mapTo U (f.app j) (component_over f j h)).choose_spec

end EtaleHomotopy.Pro.Slice

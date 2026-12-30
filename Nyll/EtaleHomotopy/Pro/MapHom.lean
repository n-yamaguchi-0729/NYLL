/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category

/-!
# Applying a functor to inverse systems

A functor acts on pro-morphisms by acting on any representatives. The
common-refinement description makes this operation independent of all
choices. We allow different sizes of source and target index.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u v' u' v'' u''

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

variable (F : C ⥤ D) {X : Pro.{w, t} C} {Y : Pro.{w', t'} C} {Z : Pro.{w'', t''} C}
  {T U : C}

/-- Apply a functor to an inverse system level by level. -/
def mapObj (X : Pro.{w, t} C) : Pro.{w, t} D := of (X.diagram ⋙ F)

/-- Apply a functor to a class of maps into a fixed object. -/
def mapTo (X : Pro.{w, t} C) : X.To T → (mapObj F X).To (F.obj T) :=
  X.desc (fun i f ↦ (mapObj F X).stage i (F.map f)) fun a f ↦ by
    rw [F.map_comp]
    exact (mapObj F X).stage_refine a (F.map f)

/-- On a class represented by a single map, apply the functor to that map. -/
@[simp]
theorem mapTo_stage (i : X.I) (f : X.diagram.obj i ⟶ T) :
    mapTo F X (X.stage i f) = (mapObj F X).stage i (F.map f) := rfl

/-- Applying a functor commutes with postcomposition. -/
theorem mapTo_post (a : T ⟶ U) (x : X.To T) :
    mapTo F X (X.post a x) = (mapObj F X).post (F.map a) (mapTo F X x) := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rw [post_stage, mapTo_stage, F.map_comp]
  rfl

/-- The action on maps of inverse systems. -/
def mapHom (f : X.Hom Y) : (mapObj F X).Hom (mapObj F Y) where
  app j := mapTo F X (f.app j)
  naturality a := by
    exact (mapTo_post F (Y.diagram.map a) _).symm.trans
      (congrArg (mapTo F X) (f.naturality a))

/-- Applying a functor commutes with pullback of a map to an object. -/
theorem mapTo_pull (f : X.Hom Y) (x : Y.To T) :
    mapTo F X (f.pull x) = (mapHom F f).pull (mapTo F Y x) := by
  obtain ⟨j, a, rfl⟩ := Y.exists_stage x
  exact mapTo_post F a (f.app j)

/-- Applying a functor preserves identity pro-morphisms. -/
@[simp]
theorem mapHom_id (X : Pro.{w, t} C) : mapHom F (Hom.id X) = Hom.id (mapObj F X) := by
  refine Hom.ext fun (i : X.I) ↦ ?_
  change (mapObj F X).stage i (F.map (𝟙 (X.diagram.obj i))) =
    (mapObj F X).stage i (𝟙 (F.obj (X.diagram.obj i)))
  rw [F.map_id]

/-- Applying a functor preserves composites of pro-morphisms. -/
theorem mapHom_comp (f : X.Hom Y) (g : Y.Hom Z) :
    mapHom F (f.comp g) = (mapHom F f).comp (mapHom F g) :=
  Hom.ext fun j ↦ mapTo_pull F f (g.app j)

end EtaleHomotopy.Pro

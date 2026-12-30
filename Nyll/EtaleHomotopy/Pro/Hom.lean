/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.ToFunctor

/-!
# Morphisms of pro-objects

A morphism is a compatible family indexed by the target of classes
of maps from source stages. This is the limit of colimits on p. 35 of
Friedlander, *Étale Homotopy of Simplicial Schemes*. Source and target
index categories may also be in different universes.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

/-- The limit, over the target index, of colimits of hom sets. -/
structure Hom (X : Pro.{w, t} C) (Y : Pro.{w', t'} C) where
  /-- The class of the morphism at each stage of the target. -/
  app (j : Y.I) : X.To (Y.diagram.obj j)
  /-- Compatibility under transition maps in the target. -/
  naturality {j k : Y.I} (a : j ⟶ k) : X.post (Y.diagram.map a) (app j) = app k

variable {X : Pro.{w, t} C} {Y : Pro.{w', t'} C}

/-- Equality is detected at all target stages. -/
@[ext]
theorem Hom.ext {f g : X.Hom Y} (h : ∀ j, f.app j = g.app j) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- The concrete limit description of a pro-morphism as a section. -/
def homEquivSections (X : Pro.{w, t} C) (Y : Pro.{w', t'} C) :
    X.Hom Y ≃ (Y.diagram ⋙ X.toFunctor).sections where
  toFun f := ⟨f.app, fun a ↦ f.naturality a⟩
  invFun s := ⟨s.val, fun a ↦ s.property a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A class at any chosen target stage is represented by an ordinary
morphism with domain some stage of the source. -/
theorem Hom.exists_stage (f : X.Hom Y) (j : Y.I) :
    ∃ i a, X.stage i a = f.app j :=
  X.exists_stage _

variable {T U : C}

/-- Precompose a class of maps to a fixed object with a pro-morphism. -/
def Hom.pull (f : X.Hom Y) : Y.To T → X.To T :=
  Y.desc (fun j a ↦ X.post a (f.app j)) fun b a ↦ by
    rw [post_comp, f.naturality]

/-- Compute precomposition at a representative of the class. -/
@[simp]
theorem Hom.pull_stage (f : X.Hom Y) (j : Y.I) (a : Y.diagram.obj j ⟶ T) :
    f.pull (Y.stage j a) = X.post a (f.app j) := rfl

/-- Precomposition commutes with postcomposition. -/
theorem Hom.pull_post (f : X.Hom Y) (a : T ⟶ U) (x : Y.To T) :
    f.pull (Y.post a x) = X.post a (f.pull x) := by
  obtain ⟨j, b, rfl⟩ := Y.exists_stage x
  rw [post_stage, pull_stage, pull_stage, post_comp]

end EtaleHomotopy.Pro

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Hom

/-!
# The category of pro-objects

Composition evaluates a compatible family by precomposing every
component with another pro-morphism. The same formula also handles
diagrams of different index sizes. Fixing both index universes gives
the category structure.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

namespace Hom

variable {X : Pro.{w, t} C} {Y : Pro.{w', t'} C} {Z : Pro.{w'', t''} C}

/-- The identity is represented by identities at each stage. -/
def id (X : Pro.{w, t} C) : X.Hom X where
  app i := X.stage i (𝟙 _)
  naturality {i j} a := by
    rw [post_stage, Category.id_comp]
    exact (congrArg (X.stage i) (Category.comp_id (X.diagram.map a)).symm).trans
      (X.stage_refine a (𝟙 _))

/-- Composition of pro-morphisms, also for differently sized indices. -/
def comp (f : X.Hom Y) (g : Y.Hom Z) : X.Hom Z where
  app k := f.pull (g.app k)
  naturality a := by rw [← pull_post, g.naturality]

/-- Pulling back along an identity leaves a class unchanged. -/
@[simp]
theorem id_pull {T : C} (x : X.To T) : (id X).pull x = x := by
  obtain ⟨i, a, rfl⟩ := X.exists_stage x
  change X.stage i (𝟙 _ ≫ a) = _
  rw [Category.id_comp]

/-- Pullback reverses composition of pro-morphisms. -/
theorem comp_pull (f : X.Hom Y) (g : Y.Hom Z) {T : C} (x : Z.To T) :
    (f.comp g).pull x = f.pull (g.pull x) := by
  obtain ⟨k, a, rfl⟩ := Z.exists_stage x
  rw [pull_stage, pull_stage, pull_post]
  rfl

/-- Left identity for composition. -/
theorem id_comp (f : X.Hom Y) : (id X).comp f = f :=
  Hom.ext fun j ↦ id_pull (f.app j)

/-- Right identity for composition. -/
theorem comp_id (f : X.Hom Y) : f.comp (id Y) = f :=
  Hom.ext fun j ↦ X.post_id (f.app j)

/-- Associativity for composition, allowing four different sizes of index. -/
theorem assoc {W : Pro C} (f : X.Hom Y) (g : Y.Hom Z) (h : Z.Hom W) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Hom.ext fun i ↦ comp_pull f g (h.app i)

end Hom

instance : Category.{max w v} (Pro.{w, t} C) where
  Hom X Y := X.Hom Y
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

variable {X Y Z : Pro.{w, t} C}

/-- The identity pro-morphism at a target stage. -/
@[simp]
theorem id_app (i : X.I) : (𝟙 X : X ⟶ X).app i = X.stage i (𝟙 _) := rfl

/-- Composition at a target stage is pullback of the second component. -/
theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z.I) :
    (f ≫ g).app k = f.pull (g.app k) := rfl

/-- Equality of arrows in the pro-category can be checked componentwise. -/
theorem hom_ext {f g : X ⟶ Y} (h : ∀ j, f.app j = g.app j) : f = g :=
  Hom.ext h

end EtaleHomotopy.Pro

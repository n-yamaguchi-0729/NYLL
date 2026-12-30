/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category

/-!
# Strict maps of pro-objects

A strict map consists of a functor on indices in the reverse direction
and a natural transformation into the target diagram. The underlying
pro-morphism forgets the choice of representatives. See Friedlander,
*Étale Homotopy of Simplicial Schemes*, p. 36.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

/-- A strict map supplies representatives natural in the target index. -/
structure Strict (X : Pro.{w, t} C) (Y : Pro.{w', t'} C) where
  /-- Choice of a source stage for each target stage. -/
  index : Y.I ⥤ X.I
  /-- The representative maps form a natural transformation. -/
  map : index ⋙ X.diagram ⟶ Y.diagram

namespace Strict

variable {X : Pro.{w, t} C} {Y : Pro.{w', t'} C} {Z : Pro.{w'', t''} C}

/-- Forgetting the representatives of a strict map yields a pro-morphism. -/
def toHom (f : Strict X Y) : X.Hom Y where
  app j := X.stage (f.index.obj j) (f.map.app j)
  naturality {j k} a := by
    rw [post_stage, ← f.map.naturality a]
    exact X.stage_refine (f.index.map a) (f.map.app k)

/-- The component of a strict map is the class of its specified representative. -/
@[simp]
theorem toHom_app (f : Strict X Y) (j : Y.I) :
    f.toHom.app j = X.stage (f.index.obj j) (f.map.app j) := rfl

/-- Identity strict map. -/
def id (X : Pro.{w, t} C) : Strict X X where
  index := 𝟭 _
  map := 𝟙 X.diagram

/-- Composition at the level of specified representatives. -/
def comp (f : Strict X Y) (g : Strict Y Z) : Strict X Z where
  index := g.index ⋙ f.index
  map := Functor.whiskerLeft g.index f.map ≫ g.map

/-- The underlying map of the strict identity. -/
@[simp]
theorem id_toHom (X : Pro.{w, t} C) : (id X).toHom = 𝟙 X := rfl

/-- The underlying morphism functor respects strict composition. -/
theorem comp_toHom (f : Strict X Y) (g : Strict Y Z) :
    (f.comp g).toHom = f.toHom.comp g.toHom := rfl

end Strict

variable {X Y Z : Pro.{w, t} C}

/-- Construct an arrow of pro-objects directly from strict map data. -/
def strict (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram) : X ⟶ Y :=
  (Strict.mk a φ).toHom

/-- Stage formula for the arrow associated with strict map data. -/
@[simp]
theorem strict_app (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram) (j : Y.I) :
    (strict a φ : X ⟶ Y).app j = X.stage (a.obj j) (φ.app j) := rfl

/-- The index identity and diagram identity induce the identity arrow. -/
@[simp]
theorem strict_id (X : Pro.{w, t} C) :
    (strict (𝟭 X.I) (𝟙 X.diagram) : X ⟶ X) = 𝟙 X := rfl

/-- Composition of arrows induced by strict maps is induced by
composition of the index functors and comparison maps. -/
theorem strict_comp (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram)
    (b : Z.I ⥤ Y.I) (ψ : b ⋙ Y.diagram ⟶ Z.diagram) :
    (strict a φ : X ⟶ Y) ≫ (strict b ψ : Y ⟶ Z) =
      (strict (b ⋙ a) (Functor.whiskerLeft b φ ≫ ψ) : X ⟶ Z) := rfl

end EtaleHomotopy.Pro

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Local coefficient systems on a simplicial set

The opposite of the category of elements of a simplicial set is its
category of simplices. A local coefficient system assigns a fiber to
each simplex and an isomorphism from the fiber of a restriction to the
fiber of the original simplex. See Friedlander, *Étale Homotopy of
Simplicial Schemes*, p. 48.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy

/-- The condition that every transition map of a coefficient diagram
is an isomorphism. -/
def isLocalSystem (X : SSet.{u}) (A : Type s) [Category.{v} A] :
    ObjectProperty (X.Elementsᵒᵖ ⥤ A) :=
  fun L ↦ ∀ ⦃x y : X.Elementsᵒᵖ⦄ (a : x ⟶ y), IsIso (L.map a)

/-- The category of `A`-valued local systems on a simplicial set. -/
abbrev LocalSystem (X : SSet.{u}) (A : Type s) [Category.{v} A] :=
  (isLocalSystem X A).FullSubcategory

namespace LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

/-- The constant local system with prescribed fiber. -/
def constant (X : SSet.{u}) (M : A) : LocalSystem X A :=
  ⟨(Functor.const _).obj M, fun {_ _} _ ↦ inferInstanceAs (IsIso (𝟙 M))⟩

/-- Pull back a local system along a simplicial map. -/
def pullback (L : LocalSystem Y A) (f : X ⟶ Y) : LocalSystem X A :=
  ⟨f.mapElements.op ⋙ L.obj, fun {_ _} a ↦ L.property (f.mapElements.op.map a)⟩

/-- Pullback by the identity is the original system. -/
@[simp]
theorem pullback_id (L : LocalSystem X A) : L.pullback (𝟙 X) = L := rfl

/-- Pullback of a composite is iterated pullback. -/
theorem pullback_comp (L : LocalSystem Z A) (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.pullback (f ≫ g) = (L.pullback g).pullback f := rfl

/-- Pullback of a constant system is constant. -/
@[simp]
theorem pullback_constant (M : A) (f : X ⟶ Y) :
    (constant Y M).pullback f = constant X M := rfl

/-- Pullback acts functorially on morphisms of coefficients. -/
def pullbackFunctor (A : Type s) [Category.{v} A] (f : X ⟶ Y) :
    LocalSystem Y A ⥤ LocalSystem X A where
  obj L := L.pullback f
  map α := ObjectProperty.homMk (Functor.whiskerLeft f.mapElements.op α.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

end LocalSystem

/-- The category of local systems varies contravariantly with the
simplicial set. -/
def localSystems (A : Type s) [Category.{v} A] :
    SSet.{u}ᵒᵖ ⥤ Cat.{max u v, max u v s} where
  obj X := Cat.of (LocalSystem X.unop A)
  map f := (LocalSystem.pullbackFunctor A f.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Isomorphism classes of local systems with their pullback maps. -/
def localSystemClasses (A : Type s) [Category.{v} A] :
    SSet.{u}ᵒᵖ ⥤ Type (max u v s) :=
  localSystems A ⋙ isomorphismClasses

end EtaleHomotopy

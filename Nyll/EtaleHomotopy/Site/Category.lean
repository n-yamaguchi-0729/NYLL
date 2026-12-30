/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Étale opens of a diagram of schemes

An object records an index and a scheme étale over the corresponding scheme.
A morphism includes the chosen index map even when distinct index maps
induce the same scheme morphism. Taking the opposite index category
recovers Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 1.4.
Its square gives the bisimplicial site used in Propositions 2.5 and 2.6.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

/-- An étale open of a diagram of schemes. -/
structure EtaleOpen (X : J ⥤ Scheme.{u}) where
  /-- The index in the diagram. -/
  level : J
  /-- An object of the ordinary small étale site at this level. -/
  obj : (X.obj level).Etale

namespace EtaleOpen

variable {X : J ⥤ Scheme.{u}}

/-- The underlying scheme of an étale open. -/
abbrev left (U : EtaleOpen X) : Scheme.{u} := U.obj.left

/-- The structural étale map. -/
abbrev hom (U : EtaleOpen X) : U.left ⟶ X.obj U.level := U.obj.hom

instance (U : EtaleOpen X) : Etale U.hom := U.obj.prop

/-- A commuting square with specified index map. -/
@[ext]
structure Hom (U V : EtaleOpen X) where
  /-- The map indexing the lower side of the square. -/
  base : U.level ⟶ V.level
  /-- The scheme morphism forming the top of the square. -/
  left : U.left ⟶ V.left
  /-- The square commutes. -/
  w : left ≫ V.hom = U.hom ≫ X.map base

attribute [reassoc] Hom.w

instance : Category.{u} (EtaleOpen X) where
  Hom := Hom
  id U := ⟨𝟙 _, 𝟙 _, by rw [X.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.base ≫ g.base, f.left ≫ g.left, by
    rw [Category.assoc, g.w, ← Category.assoc, f.w, Category.assoc, X.map_comp]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable {U V W : EtaleOpen X}

/-- Morphisms agree if their index maps and their scheme maps agree. -/
@[ext]
theorem hom_ext {f g : U ⟶ V} (hb : f.base = g.base) (hl : f.left = g.left) : f = g :=
  Hom.ext hb hl

@[simp] theorem id_base (U : EtaleOpen X) : Hom.base (𝟙 U) = 𝟙 U.level := rfl

@[simp] theorem id_left (U : EtaleOpen X) : Hom.left (𝟙 U) = 𝟙 U.left := rfl

@[simp] theorem comp_base (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).base = f.base ≫ g.base := rfl

@[simp] theorem comp_left (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left := rfl

/-- Forget the étale map, retaining the index. -/
@[simps]
def projection (X : J ⥤ Scheme.{u}) : EtaleOpen X ⥤ J where
  obj U := U.level
  map f := f.base

/-- Forget the index and the structural morphism. -/
@[simps]
def forget (X : J ⥤ Scheme.{u}) : EtaleOpen X ⥤ Scheme.{u} where
  obj U := U.left
  map f := f.left

end EtaleOpen

/-- Inclusion of the ordinary small étale category at a fixed level. -/
abbrev levelInclusion (X : J ⥤ Scheme.{u}) (n : J) :
    (X.obj n).Etale ⥤ EtaleOpen X where
  obj U := ⟨n, U⟩
  map f := ⟨𝟙 n, f.left, by
    rw [X.map_id, Category.comp_id]
    exact f.w.trans (Category.comp_id _)⟩
  map_id U := EtaleOpen.hom_ext rfl rfl
  map_comp f g := EtaleOpen.hom_ext (Category.id_comp _).symm rfl

variable {X : J ⥤ Scheme.{u}} {n : J}

@[simp] theorem levelInclusion_map_base {U V : (X.obj n).Etale} (f : U ⟶ V) :
    ((levelInclusion X n).map f).base = 𝟙 n := rfl

@[simp] theorem levelInclusion_map_left {U V : (X.obj n).Etale} (f : U ⟶ V) :
    ((levelInclusion X n).map f).left = f.left := rfl

instance : (levelInclusion X n).Faithful where
  map_injective h := (Scheme.Etale.forget _).map_injective
    (Over.OverMorphism.ext (congrArg EtaleOpen.Hom.left h))

end EtaleHomotopy

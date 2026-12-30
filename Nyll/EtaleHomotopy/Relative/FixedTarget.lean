/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Nyll.EtaleHomotopy.Relative.TargetCofiltered

/-!
# The strict fiber over a fixed target

The category with a single prescribed target is the case of a constant
one-object diagram. Its arrows are special source maps over the identity
of the target. In a general diagram these identify with the vertical
arrows of the projection to the index.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe v w u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

/-- The diagram consisting of a single prescribed hypercover. -/
abbrev fixedTarget (V : SpecialHypercover (x ≫ f)) :
    PUnit.{1} ⥤ SpecialHypercover (x ≫ f) := (Functor.const _).obj V

/-- Relative hypercovers of a given map with target fixed to be V. -/
abbrev FixedRelative (V : SpecialHypercover (x ≫ f)) := RelativeSystem (fixedTarget V)

/-- The homotopy category with all homotopies stationary over V. -/
abbrev FixedRelativeHR (V : SpecialHypercover (x ≫ f)) := RelativeSystemHR (fixedTarget V)

namespace RelativeSystem

variable {I : Type w} [Category.{v} I] (D : I ⥤ SpecialHypercover (x ≫ f)) (i : I)

/-- Regard an object over the chosen target as indexed by i. -/
def expand : FixedRelative (D.obj i) ⥤ RelativeSystem D where
  obj U := ⟨i, U.source, U.map, U.special, U.w⟩
  map a := ⟨𝟙 i, a.source, by
    erw [D.map_id]
    exact a.square⟩
  map_id _ := Hom.ext rfl rfl
  map_comp _ _ := Hom.ext (Category.id_comp _).symm rfl

/-- Regard a vertical map between expanded objects as a fixed-target map. -/
def ofVertical {U V : FixedRelative (D.obj i)}
    (a : (expand D i).obj U ⟶ (expand D i).obj V) (h : a.index = 𝟙 i) : U ⟶ V :=
  ⟨eqToHom (Subsingleton.elim U.index V.index), a.source, by
    have ha := a.square
    erw [h, D.map_id] at ha
    exact ha⟩

theorem ofVertical_expand {U V : FixedRelative (D.obj i)} (a : U ⟶ V) :
    ofVertical D i ((expand D i).map a) rfl = a :=
  Hom.ext (Subsingleton.elim _ _) rfl

theorem expand_ofVertical {U V : FixedRelative (D.obj i)}
    (a : (expand D i).obj U ⟶ (expand D i).obj V) (h : a.index = 𝟙 i) :
    (expand D i).map (ofVertical D i a h) = a := Hom.ext h.symm rfl

/-- The comparison from the fixed-target category to the categorical fiber. -/
def includeFiber : FixedRelative (D.obj i) ⥤ (projection D).Fiber i where
  obj U := ⟨(expand D i).obj U, rfl⟩
  map a := ⟨(expand D i).map a, IsHomLift.map (projection D) ((expand D i).map a)⟩
  map_id _ := Subtype.ext ((expand D i).map_id _)
  map_comp _ _ := Subtype.ext ((expand D i).map_comp _ _)

instance : (includeFiber D i).Full where
  map_surjective {U V} a := by
    have h : 𝟙 i = a.val.index :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (projection D) ((expand D i).obj U)
        ((expand D i).obj V) (𝟙 i) a.val a.property
    exact ⟨ofVertical D i a.val h.symm, Subtype.ext (expand_ofVertical D i a.val h.symm)⟩

instance : (includeFiber D i).Faithful where
  map_injective {U V} a b h := by
    have e : (expand D i).map a = (expand D i).map b := congrArg Subtype.val h
    have H := congrArg Hom.source e
    exact Hom.ext (Subsingleton.elim _ _) H

instance : (includeFiber D i).EssSurj where
  mem_essImage U := by
    obtain ⟨⟨j, A, p, hp, w⟩, hj⟩ := U
    change j = i at hj
    subst j
    exact ⟨⟨PUnit.unit, A, p, hp, w⟩, ⟨Iso.refl _⟩⟩

instance : (includeFiber D i).IsEquivalence where

/-- For any prescribed diagram the strict fiber is the category of relative
hypercovers with the chosen target. -/
def fiberEquivalence : FixedRelative (D.obj i) ≌ (projection D).Fiber i :=
  (includeFiber D i).asEquivalence

end RelativeSystem

end EtaleHomotopy

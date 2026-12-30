/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Transport of extension classes with specified coefficient maps

A commutative square of extensions is expressed by two composites in
the same Ext group. This allows the coefficient maps on the initial and
final term of an open-closed sequence to be used without choosing any
inverses.
-/

@[expose] public section

universe a b

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace EtaleCohomology.Classical

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D]
    {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y Z : C} {m n k : ℕ}

/-- An extension is carried to a second extension by an exact functor
and maps at both endpoints. -/
def TransportsExt (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (u : F.obj X ⟶ X) (v : F.obj Y ⟶ Y) (x y : Ext.{a} X Y m) : Prop :=
  (x.mapExactFunctor F).comp (Ext.mk₀ v) (add_zero m) =
    (Ext.mk₀ u).comp y (zero_add m)

variable {u : F.obj X ⟶ X} {v : F.obj Y ⟶ Y} {w : F.obj Z ⟶ Z}
    {x x' : Ext.{a} X Y m} {y y' : Ext.{a} Y Z n}

namespace TransportsExt

/-- Transport commutes with the Yoneda product. -/
theorem comp (hx : TransportsExt F u v x x') (hy : TransportsExt F v w y y')
    (h : m + n = k) : TransportsExt F u w (x.comp y h) (x'.comp y' h) := by
  unfold TransportsExt at hx hy ⊢
  rw [Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, hy,
    ← Ext.comp_assoc_of_second_deg_zero, hx]
  exact Ext.comp_assoc _ _ _ (zero_add _) h (by omega)

/-- A morphism from the image of the short exact sequence transports
its extension class. -/
theorem extClass {S : ShortComplex C} (hs : S.ShortExact) (φ : S.map F ⟶ S) :
    TransportsExt F φ.τ₃ φ.τ₁ hs.extClass hs.extClass := by
  unfold TransportsExt
  rw [Ext.mapExactFunctor_extClass]
  exact (hs.map_of_exact F).extClass_naturality hs φ

/-- Transport after passing through an exact functor and a comparison
of the two pullbacks. -/
theorem map (hx : TransportsExt F u v x x') (P : C ⥤ D) (G : D ⥤ D)
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : P ⋙ G ⟶ F ⋙ P) :
    TransportsExt G (τ.app X ≫ P.map u) (τ.app Y ≫ P.map v)
      (x.mapExactFunctor P) (x'.mapExactFunctor P) := by
  unfold TransportsExt at hx ⊢
  have hn := Ext.mapExactFunctor_comp_mk₀_natTransApp x τ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hn
  have hh := congrArg (fun z : Ext.{a} (F.obj X) Y m =>
    (z.mapExactFunctor P : Ext.{b} _ _ m)) hx
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hh
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hn,
    Ext.comp_assoc_of_third_deg_zero, hh, Ext.mk₀_comp_mk₀_assoc]

end TransportsExt

end EtaleCohomology.Classical

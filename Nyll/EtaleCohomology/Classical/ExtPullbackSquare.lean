/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Naturality of pullback on Ext in a change of coefficients

The functors need only commute by a transformation. Its value at the
coefficient object is incorporated into the pullback on the right.
-/

public section

universe a b c d

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace EtaleCohomology.Classical

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Pulling back a cohomology class and lifting its coefficient universe
commute once the two identifications of the source agree. -/
theorem mapExactFunctor_pullback_square
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
    [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} C'] [HasExt.{d} D']
    (F : C ⥤ D) (G : C' ⥤ D') (P : C ⥤ C') (Q : D ⥤ D')
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⋙ G ⟶ F ⋙ Q) {A B : C} {A' : C'} {U V : D} {U' : D'}
    (t : A' ⟶ P.obj A) (v : U' ⟶ Q.obj U) (l : U ⟶ F.obj A) (l' : U' ⟶ G.obj A')
    (h : v ≫ Q.map l = l' ≫ G.map t ≫ τ.app A) (r : F.obj B ⟶ V)
    {i : ℕ} (x : Ext.{a} A B i) :
    (Ext.mk₀ v).comp
        ((((Ext.mk₀ l).comp (x.mapExactFunctor F) (zero_add i)).comp
          (Ext.mk₀ r) (add_zero i)).mapExactFunctor Q) (zero_add i) =
      (Ext.mk₀ l').comp
        ((((Ext.mk₀ t).comp (x.mapExactFunctor P) (zero_add i)).mapExactFunctor G).comp
          (Ext.mk₀ (τ.app B ≫ Q.map r)) (add_zero i)) (zero_add i) := by
  have ht := Ext.mapExactFunctor_comp_mk₀_natTransApp x τ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at ht
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, h,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    ← Ext.mk₀_comp_mk₀ (τ.app B),
    ← Ext.comp_assoc_of_third_deg_zero ((x.mapExactFunctor P).mapExactFunctor G)
      (Ext.mk₀ (τ.app B)), ht, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc]

end EtaleCohomology.Classical

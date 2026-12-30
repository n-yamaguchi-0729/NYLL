/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Products with disjoint supports

The open-closed sequence decomposes the identity functor into two terms.
An extension vanishing on the closed part factors through the first.
A second extension vanishing on the open part kills that factor.
-/

public section

universe a b c d

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction

namespace EtaleCohomology.Classical

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D]

/-- A natural transformation invertible at the target of an extension
detects vanishing under the first of two exact functors. -/
theorem mapExactFunctor_zero_of_natTrans
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) {A B : C} [IsIso (τ.app B)] {n : ℕ} (x : Ext.{a} A B n)
    (hx : x.mapExactFunctor G = (0 : Ext.{b} _ _ n)) :
    x.mapExactFunctor F = (0 : Ext.{b} _ _ n) := by
  apply (postcomp_mk₀_bijective_of_isIso (X := F.obj A) (τ.app B) n).injective
  rw [postcomp_apply, Ext.mapExactFunctor_comp_mk₀_natTransApp, hx, Ext.comp_zero, map_zero]

/-- Passage to a different coefficient universe preserves the kernel of
restriction whenever the comparison is invertible at the second endpoint. -/
theorem mapExactFunctor_zero_of_square
    {C' D' : Type*} [Category* C'] [Category* D'] [Abelian C'] [Abelian D']
    [HasExt.{c} C'] [HasExt.{d} D']
    (F : C ⥤ D) (G : C' ⥤ D') (P : C ⥤ C') (Q : D ⥤ D')
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⋙ G ⟶ F ⋙ Q) {A B : C} [IsIso (τ.app B)] {n : ℕ} (x : Ext.{a} A B n)
    (hx : x.mapExactFunctor F = (0 : Ext.{b} _ _ n)) :
    (x.mapExactFunctor P).mapExactFunctor G = (0 : Ext.{d} _ _ n) := by
  rw [← Ext.comp_mapExactFunctor]
  apply mapExactFunctor_zero_of_natTrans τ
  rw [Ext.comp_mapExactFunctor, hx, Ext.mapExactFunctor_zero]

end

/-- The product vanishes if the left factor dies on the closed part
and the right factor dies on the complementary open part. Only exact
functors and the short exact sequence at the shared coefficient are needed. -/
theorem comp_eq_zero_of_disjoint_support
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} E]
    {I : C ⥤ D} {R : D ⥤ C} {L : E ⥤ C} {J : C ⥤ E}
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J]
    (i : I ⊣ R) (j : L ⊣ J) {A B Z : C}
    {w : j.counit.app B ≫ i.unit.app B = 0}
    (hs : (ShortComplex.mk (j.counit.app B) (i.unit.app B) w).ShortExact)
    {m n k : ℕ} (x : Ext.{a} A B m) (y : Ext.{a} B Z n) (h : m + n = k)
    (hx : x.mapExactFunctor I = (0 : Ext.{b} _ _ m))
    (hy : y.mapExactFunctor J = (0 : Ext.{c} _ _ n)) :
    x.comp y h = 0 := by
  have hu := Ext.mapExactFunctor_comp_mk₀_natTransApp x i.unit
  rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor, hx, Ext.mapExactFunctor_zero,
    Ext.comp_zero] at hu
  have hv := Ext.mapExactFunctor_comp_mk₀_natTransApp y j.counit
  rw [Ext.id_mapExactFunctor, Ext.comp_mapExactFunctor, hy, Ext.mapExactFunctor_zero,
    Ext.zero_comp] at hv
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₂ A hs x hu
  rw [← hz, Ext.comp_assoc_of_second_deg_zero]
  exact (congrArg (fun e => z.comp e h) hv.symm).trans (by rw [Ext.comp_zero])

end EtaleCohomology.Classical

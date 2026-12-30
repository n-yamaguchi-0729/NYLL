/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtPullbackSquare
public import StacksFrontier.CategoryTheory.Abelian.ExtUnitAction

/-!
# A right Ext action through a change of coefficients

Apply an exact functor to a self-extension and transport both endpoints
by the same isomorphism. The induced endomorphism of graded cohomology
can be computed before or after this comparison. The square lemma also
allows the coefficient change to raise the universe of the Ext groups.
-/

public section

universe a b c d

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtUnitAction

namespace EtaleCohomology.Classical

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A B : C} {U V : D} {i j k : ℕ}

/-- A map on Ext defined by comparison at the source and transport at
the target intertwines Yoneda composition with the transported class. -/
theorem sandwich_mapExactFunctor_comp (u : U ⟶ F.obj A) (e : F.obj B ≅ V)
    (x : Ext.{a} A B i) (y : Ext.{a} B B j) (h : i + j = k) :
    sandwich u ((x.comp y h).mapExactFunctor F) e.hom =
      (sandwich u (x.mapExactFunctor F) e.hom).comp
        (sandwich e.inv (y.mapExactFunctor F) e.hom) h := by
  simp only [sandwich, Ext.mapExactFunctor_comp]
  rw [Ext.comp_assoc (Ext.mk₀ u) _ _ (zero_add i) h (by omega),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    e.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero]

/-- The corresponding self-extensions agree for a square of exact
functors whose comparison is compatible at the coefficient object. -/
theorem sandwich_mapExactFunctor_square {C' D' : Type*} [Category* C'] [Category* D']
    [Abelian C'] [Abelian D'] [HasExt.{c} C'] [HasExt.{d} D']
    (G : C' ⥤ D') (P : C ⥤ C') (Q : D ⥤ D')
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⋙ G ⟶ F ⋙ Q) {A' : C'} {U' : D'}
    (e : F.obj A ≅ U) (t : P.obj A ≅ A') (v : Q.obj U ≅ U') (e' : G.obj A' ≅ U')
    (he : τ.app A ≫ Q.map e.hom ≫ v.hom = G.map t.hom ≫ e'.hom)
    (x : Ext.{a} A A i) :
    sandwich v.inv ((sandwich e.inv (x.mapExactFunctor F) e.hom).mapExactFunctor Q) v.hom =
      sandwich e'.inv ((sandwich t.inv (x.mapExactFunctor P) t.hom).mapExactFunctor G) e'.hom := by
  have h : v.inv ≫ Q.map e.inv = e'.inv ≫ G.map t.inv ≫ τ.app A := by
    apply (cancel_mono (Q.map e.hom ≫ v.hom)).mp
    rw [Category.assoc, Category.assoc, Category.assoc, he, ← Category.assoc (G.map _),
      ← G.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id,
      ← Category.assoc (Q.map _), ← Q.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  have hx := mapExactFunctor_pullback_square F G P Q τ t.inv v.inv e.inv e'.inv h e.hom x
  simp only [sandwich, ← Ext.comp_assoc_of_third_deg_zero]
  rw [hx]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc, he]

end EtaleCohomology.Classical

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Comparing restrictions on extensions

For a change of coefficients commuting with two inverse images, the
comparison need only be invertible on the two coefficients of interest.
This is useful for lifting the coefficient universe on the small étale site:
only constant sheaves occur at the ends of the extensions.
-/

public section

universe a b c d

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.ExtAdjunction

namespace EtaleCohomology.Classical

/-- Descend injectivity and surjectivity separately along a square with
bijective sides. This keeps the endpoint of weak Lefschetz available. -/
theorem injective_surjective_of_comparison {A B C D : Type*}
    (f : A → B) (g : C → D) (p : A → C) (q : B → D)
    (hp : Function.Bijective p) (hq : Function.Bijective q) (h : ∀ x, g (p x) = q (f x)) :
    (Function.Injective g → Function.Injective f) ∧
    (Function.Surjective g → Function.Surjective f) := by
  constructor
  · intro hg x y hxy
    exact hp.injective (hg ((h x).trans ((congrArg q hxy).trans (h y).symm)))
  · intro hg y
    obtain ⟨z, hz⟩ := hg (q y)
    obtain ⟨x, rfl⟩ := hp.surjective z
    exact ⟨x, hq.injective ((h x).symm.trans hz)⟩

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- Compare the Ext maps of two exact functors after fully faithful change
of coefficients on the relevant Ext groups. The natural transformation is
only required to be invertible at the two endpoints. -/
theorem mapExt_of_comparison
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
    [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} C'] [HasExt.{d} D']
    (F : C ⥤ D) (G : C' ⥤ D') (P : C ⥤ C') (Q : D ⥤ D')
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⋙ G ⟶ F ⋙ Q) {A B : C} {A' B' : C'} (e : A' ≅ P.obj A) (e' : P.obj B ≅ B')
    [IsIso (τ.app A)] [IsIso (τ.app B)] (i : ℕ)
    (hP : Function.Bijective (P.mapExtAddHom A B i))
    (hQ : Function.Bijective (Q.mapExtAddHom (F.obj A) (F.obj B) i)) :
    (Function.Injective (G.mapExtAddHom A' B' i) → Function.Injective (F.mapExtAddHom A B i)) ∧
    (Function.Surjective (G.mapExtAddHom A' B' i) →
      Function.Surjective (F.mapExtAddHom A B i)) := by
  let l := G.map e.hom ≫ τ.app A
  let r := inv (τ.app B) ≫ G.map e'.hom
  let p : Ext.{a} A B i → Ext.{c} A' B' i :=
    (Ext.mk₀ e.hom).precomp B' (zero_add i) ∘
      (Ext.mk₀ e'.hom).postcomp (P.obj A) (add_zero i) ∘ P.mapExtAddHom A B i
  let q : Ext.{b} (F.obj A) (F.obj B) i → Ext.{d} (G.obj A') (G.obj B') i :=
    (Ext.mk₀ l).precomp (G.obj B') (zero_add i) ∘
      (Ext.mk₀ r).postcomp (Q.obj (F.obj A)) (add_zero i) ∘ Q.mapExtAddHom _ _ i
  have hp : Function.Bijective p :=
    (precomp_mk₀_bijective_of_isIso e.hom i).comp
      ((postcomp_mk₀_bijective_of_isIso e'.hom i).comp hP)
  have hq : Function.Bijective q :=
    (precomp_mk₀_bijective_of_isIso l i).comp
      ((postcomp_mk₀_bijective_of_isIso r i).comp hQ)
  refine injective_surjective_of_comparison _ _ p q hp hq ?_
  intro x
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp x τ
  rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at h
  change ((Ext.mk₀ e.hom).comp ((x.mapExactFunctor P).comp (Ext.mk₀ e'.hom) (add_zero i))
      (zero_add i)).mapExactFunctor G =
    (Ext.mk₀ l).comp (((x.mapExactFunctor F).mapExactFunctor Q).comp
      (Ext.mk₀ r) (add_zero i)) (zero_add i)
  have he : ((x.mapExactFunctor P).mapExactFunctor G).comp
      (Ext.mk₀ (G.map e'.hom)) (add_zero i) =
      (Ext.mk₀ (τ.app A)).comp (((x.mapExactFunctor F).mapExactFunctor Q).comp
        (Ext.mk₀ r) (add_zero i)) (zero_add i) := by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← h,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    dsimp only [r]
    rw [IsIso.hom_inv_id_assoc]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, he, Ext.mk₀_comp_mk₀_assoc]

end EtaleCohomology.Classical

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.MapAlongAcyclic
public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Self-extensions under a fully faithful exact functor

If the functor carries injectives to objects acyclic for a specified
source, the Yoneda algebras agree. We keep the source isomorphism
explicit so that the comparison also applies to a change of universes.
-/

@[expose] public noncomputable section

universe a b

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ExtAdjunction Stacks.Cohomology.ExtComparison

namespace EtaleCohomology.Classical

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} {B : D} (e : F.obj A ≅ B)
    (hI : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{b} B (F.obj I) (n + 1)))

/-- The comparison on self-extensions, with both endpoints transported. -/
def selfExtAddEquiv (i : ℕ) : Ext.{a} A A i ≃+ Ext.{b} B B i := by
  have hu (M : C) : Function.Bijective (fun f : A ⟶ M => e.inv ≫ F.map f) := by
    constructor
    · intro f g h
      exact F.map_injective ((cancel_epi e.inv).mp h)
    · intro g
      refine ⟨F.preimage (e.hom ≫ g), ?_⟩
      dsimp only
      rw [F.map_preimage, Iso.inv_hom_id_assoc]
  exact AddEquiv.ofBijective (((Ext.mk₀ e.hom).postcomp B (add_zero i)).comp
    (extMapAlong.{a, b} F e.inv A i)) ((postcomp_mk₀_bijective_of_isIso e.hom i).comp
      (extMapAlong_bijective_of_subsingleton F e.inv hu hI A i))

/-- Transport through the two endpoint isomorphisms preserves Yoneda composition. -/
theorem selfExtAddEquiv_comp {i j k : ℕ} (x : Ext.{a} A A i) (y : Ext.{a} A A j)
    (h : i + j = k) :
    selfExtAddEquiv F e hI k (x.comp y h) =
      (selfExtAddEquiv F e hI i x).comp (selfExtAddEquiv F e hI j y) h := by
  let a := Ext.mk₀ e.inv
  let b := Ext.mk₀ e.hom
  let u := x.mapExactFunctor F
  let v := y.mapExactFunctor F
  change (a.comp ((x.comp y h).mapExactFunctor F) (zero_add k)).comp b (add_zero k) =
    ((a.comp u (zero_add i)).comp b (add_zero i)).comp
      ((a.comp v (zero_add j)).comp b (add_zero j)) h
  rw [← Ext.comp_assoc_of_third_deg_zero _ _ _ h, Ext.comp_assoc_of_second_deg_zero,
    show b.comp (a.comp v (zero_add j)) (zero_add j) = v by
      dsimp only [b, a]
      rw [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp],
    Ext.comp_assoc a u v (zero_add i) h (by simpa only [zero_add] using h),
    Ext.mapExactFunctor_comp]

end EtaleCohomology.Classical

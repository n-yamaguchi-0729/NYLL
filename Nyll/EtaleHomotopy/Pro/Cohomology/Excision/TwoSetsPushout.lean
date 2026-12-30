/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.TwoSets
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# A pushout of small simplices

Let a map identify the second members of two covers and have the first
member of the source cover as the inverse image of the first member of
the target. The square of small singular simplices with these first
members is a pushout. In each degree, simplices not lying in the first
member have a unique lift in the second.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Excision

open Subdivision

variable {X Y : TopCat.{u}} {U V : Set X} {U' V' : Set Y} (f : X ⟶ Y)
  (hU : Set.MapsTo f U U') (hV : Set.MapsTo f V V') (n : ℕ)

private theorem first_injective (U V : Set X) :
    Function.Injective ((first U V).app (op ⦋n⦌)) := by
  have := mono_first U V
  exact (mono_iff_injective _).mp inferInstance

private theorem pullback_first (hpre : ∀ x, f x ∈ U' → x ∈ U) :
    IsPullback ((TopCat.toSSet.map (subspaceMap f hU)).app (op ⦋n⦌))
      ((first U V).app _) ((first U' V').app _) ((twoSetsMap f hU hV).app _) := by
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun _ _ h ↦ first_injective n U V h.2, fun x y e ↦ ?_⟩
  have h : y ∈ Set.range ((first U V).app _) := by
    refine mem_range_first U V y fun t ↦ hpre _ ?_
    have ht := congrArg (fun z ↦ TopCat.toSSetObjEquiv Y _ z t) (Subtype.ext_iff.mp e)
    exact ht ▸ (TopCat.toSSetObjEquiv _ _ x t).property
  obtain ⟨z, rfl⟩ := h
  exact ⟨z, first_injective n U' V' e.symm, rfl⟩

private theorem jointly_surjective (g : TopCat.of V' ⟶ X) (hg : ∀ t, g t ∈ V)
    (hfg : ∀ t, f (g t) = t.val) :
    Set.range ((first U' V').app (op ⦋n⦌)) ∪ Set.range ((twoSetsMap f hU hV).app _) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  by_cases hy : y ∈ Set.range ((first U' V').app _)
  · exact Or.inl hy
  let z := intoSubset V' y.val (mem_second _ _ y hy)
  let x := (TopCat.toSSet.map g).app _ z
  have hx : x ∈ (twoSets U V).obj _ :=
    (mem_twoSets U V x).mpr (Or.inr fun t ↦ hg (TopCat.toSSetObjEquiv _ _ z t))
  refine Or.inr ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  apply (TopCat.toSSetObjEquiv Y _).injective
  exact ContinuousMap.ext fun t ↦ hfg (TopCat.toSSetObjEquiv _ _ z t)

private theorem injective_off_first (hinj : Set.InjOn f V)
    (x y : (twoSets U V).toSSet _⦋n⦌)
    (hx : x ∉ Set.range ((first U V).app _)) (hy : y ∉ Set.range ((first U V).app _))
    (e : (twoSetsMap f hU hV).app _ x = (twoSetsMap f hU hV).app _ y) :
    x = y := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv X _).injective
  exact ContinuousMap.ext fun t ↦ hinj (mem_second _ _ x hx t) (mem_second _ _ y hy t)
    (congrArg (fun z ↦ TopCat.toSSetObjEquiv Y _ z t) (Subtype.ext_iff.mp e))

/-- A homeomorphism on the second members and a pullback on the first
members give a pushout of the small simplicial sets. -/
theorem twoSets_pushout (hpre : ∀ x, f x ∈ U' → x ∈ U)
    (g : TopCat.of V' ⟶ X) (hg : ∀ t, g t ∈ V) (hfg : ∀ t, f (g t) = t.val)
    (hinj : Set.InjOn f V) :
    IsPushout (TopCat.toSSet.map (subspaceMap f hU)) (first U V)
      (first U' V') (twoSetsMap f hU hV) where
  w := (first_twoSetsMap f hU hV).symm
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨n⟩⟩ ↦ by
    have := mono_first U' V'
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).invFun (IsPushout.isColimit ?_)
    exact Types.isPushout_of_isPullback_of_mono' (pullback_first f hU hV n hpre)
      (jointly_surjective f hU hV n g hg hfg) (injective_off_first f hU hV n hinj))⟩

end EtaleHomotopy.Excision

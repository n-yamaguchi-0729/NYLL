/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.RelativeLift
public import Nyll.EtaleHomotopy.Whitehead.AdjunctionCoskeleton

/-!
# Lifting a map one step up the coskeleton tower

Only the values in the new dimension need to admit lifts. The lower
dimensions are uniquely determined, so all the boundary compatibility
conditions follow, including those on the prescribed subspace.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton

variable {A B Z : SSet.{u}} {n m : ℕ}

/-- The transition between consecutive coskeleta is bijective on each
simplex type retained by the lower stage. -/
theorem bijective_coskeleton_lower (Z : SSet.{u}) (hm : m ≤ n) :
    Function.Bijective ((lower Z (Nat.le_succ n)).app (op ⦋m⦌)) := by
  have hu := (isIso_iff_bijective _).mp (unit_app Z (hm.trans (Nat.le_succ n)))
  apply (Function.Bijective.of_comp_iff _ hu).mp
  change Function.Bijective (((unit (n + 1)).app Z ≫ lower Z (Nat.le_succ n)).app (op ⦋m⦌))
  rw [unit_lower]
  exact (isIso_iff_bijective _).mp (unit_app Z hm)

variable (i : A ⟶ B) [Mono i] (g : A ⟶ (SSet.cosk (n + 1)).obj Z)
  (f : B ⟶ (SSet.cosk n).obj Z)
  (e : i ≫ f = g ≫ lower Z (Nat.le_succ n))
  (h : ∀ x : B _⦋n + 1⦌, ∃ t : Z _⦋n + 1⦌, ((unit n).app Z).app _ t = f.app _ x)

include e h in
/-- Lift through one coskeleton transition, keeping the given values on
the subspace and projecting to the prescribed map everywhere. -/
theorem lift_coskeleton_over :
    ∃ b : B ⟶ (SSet.cosk (n + 1)).obj Z,
      i ≫ b = g ∧ b ≫ lower Z (Nat.le_succ n) = f := by
  let p := lower Z (Nat.le_succ n)
  have hs (d : ℕ) (hd : d ≤ n + 1) (x : B _⦋d⦌) :
      ∃ t : (SSet.cosk (n + 1)).obj Z _⦋d⦌, p.app _ t = f.app _ x := by
    obtain hd | rfl := hd.lt_or_eq
    · exact (bijective_coskeleton_lower Z (Nat.le_of_lt_succ hd)).surjective _
    obtain ⟨t, ht⟩ := h x
    refine ⟨((unit (n + 1)).app Z).app _ t, ?_⟩
    exact (congrArg (fun a : Z ⟶ (SSet.cosk n).obj Z ↦ a.app _ t)
      (unit_lower Z (Nat.le_succ n))).trans ht
  obtain ⟨a, ha, hap⟩ := exists_skeletal_lift (n + 1) i p g f e
    (fun _ hd ↦ (bijective_coskeleton_lower Z (Nat.le_of_lt_succ hd)).injective) hs
  have := truncation_skeleton i (n + 1)
  let b := extend (n + 1) (skeletonOfMono i (n + 2)).ι a
  have hb : (skeletonOfMono i (n + 2)).ι ≫ b = a := comp_extend _ _ _
  refine ⟨b, ?_, ?_⟩
  · rw [← intoSkeleton_ι i (n + 2), Category.assoc, hb, ha]
  · have := truncation_skeleton i n
    apply Coskeleton.hom_ext n (skeletonOfMono i (n + 1)).ι
    change (r i (n + 1) ≫ (skeletonOfMono i (n + 2)).ι) ≫ b ≫ p = _
    rw [Category.assoc, ← Category.assoc (skeletonOfMono i (n + 2)).ι, hb, hap]
    rfl

include e h in
/-- The given subspace map extends to the next coskeleton once each
simplex in the new dimension admits a lift. -/
theorem lift_coskeleton :
    ∃ b : B ⟶ (SSet.cosk (n + 1)).obj Z, i ≫ b = g := by
  obtain ⟨b, hb, _⟩ := lift_coskeleton_over i g f e h
  exact ⟨b, hb⟩

end EtaleHomotopy.Whitehead

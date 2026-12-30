/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.Edges
public import Nyll.EtaleHomotopy.Whitehead.Low.Triangles
public import Nyll.EtaleHomotopy.Whitehead.RelativeSkeleton

/-!
# Extending simplicial maps across the first three relative skeleta

For a connected Kan target the cocycle of the fundamental groupoid controls
the entire extension through dimension two. A given extension of the edge
cocycle is realized exactly, including its values away from the source.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Whitehead

variable {A B K : SSet.{u}} {G : Type v} [Group G]

/-- A fully faithful description of monodromy detects extensions through
dimension two. The extension realizes the specified cocycle on every edge. -/
theorem exists_low_extension [KanComplex K] (x : K _⦋0⦌)
    (c : EdgeCocycle G K) [c.monodromy.Full] [c.monodromy.Faithful]
    (i : A ⟶ B) [Mono i] (g : A ⟶ K) (b : EdgeCocycle G B)
    (hb : b.pullback i = c.pullback g) :
    ∃ h : (skeletonOfMono i 3 : SSet) ⟶ K, intoSkeleton i 3 ≫ h = g ∧
      b.pullback (skeletonOfMono i 3).ι = c.pullback h := by
  obtain ⟨u, hu, _⟩ := exists_attach_zero (inv (intoSkeleton i 0) ≫ g) (fun _ ↦ x)
  obtain ⟨v, hv, hl⟩ := exists_attach_edges c b u
  have hi : intoSkeleton i 2 ≫ v = g := by
    rw [← intoSkeleton_next i 1, Category.assoc, hv, ← intoSkeleton_next i 0,
      Category.assoc, hu, IsIso.hom_inv_id_assoc]
  have he (e : B _⦋1⦌) : c.c (v.app _ (skeletonSimplex i e)) = b.c e := by
    by_cases h : e ∈ Set.range (i.app _)
    · obtain ⟨a, rfl⟩ := h
      have ha : v.app _ (skeletonSimplex i (i.app _ a)) = g.app _ a :=
        congrArg (fun k : A ⟶ K ↦ k.app _ a) hi
      rw [ha]
      exact congrArg (fun l : EdgeCocycle G A ↦ l.c a) hb.symm
    · exact hl e h
  obtain ⟨w, hw⟩ := exists_attach_triangles c b v he
  refine ⟨w, ?_, ?_⟩
  · rw [← intoSkeleton_next i 2, Category.assoc, hw, hi]
  · apply EdgeCocycle.ext
    funext a
    have ha : w.app _ a = v.app _ (skeletonSimplex i a.val) :=
      congrArg (fun k : (skeletonOfMono i 2 : SSet) ⟶ K ↦
        k.app _ (skeletonSimplex i a.val)) hw
    rw [c.pullback_c, ha]
    exact (he a.val).symm

/-- Every connected Kan complex admits one cocycle detecting extension
of maps over the relative two-skeleton for every monomorphism. -/
theorem exists_low_cocycle (K : SSet.{u}) [KanComplex K] [K.IsPreconnected]
    [Nonempty (K _⦋0⦌)] :
    ∃ (G : Type u) (_ : Group G) (c : EdgeCocycle G K),
      ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (g : A ⟶ K) (b : EdgeCocycle G B),
        b.pullback i = c.pullback g →
        ∃ h : (skeletonOfMono i 3 : SSet) ⟶ K, intoSkeleton i 3 ≫ h = g := by
  let x := Classical.arbitrary (K _⦋0⦌)
  refine ⟨fundamentalGroup x, inferInstance, fundamentalCocycle x, ?_⟩
  intro A B i _ g b hb
  obtain ⟨h, hh, _⟩ := exists_low_extension x (fundamentalCocycle x) i g b hb
  exact ⟨h, hh⟩

end EtaleHomotopy.Whitehead

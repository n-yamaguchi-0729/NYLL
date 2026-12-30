/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.Attachment

/-!
# Modification in one relative skeletal degree

The compatibility equations for prescribed values on all simplices
of one dimension are checked separately on the new cells, the image of
the source, and the degeneracies.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

variable {A B K : SSet.{u}} {d : ℕ}

/-- Modify all simplices in the top dimension of a relative skeleton,
keeping the given lower-dimensional map and its restriction to the source. -/
theorem modify_relative_skeleton (i : A ⟶ B) (f : B ⟶ K)
    (y : B _⦋d + 1⦌ → K _⦋d + 1⦌)
    (hy : ∀ x j, K.δ j (y x) = K.δ j (f.app _ x))
    (hd : ∀ x ∈ B.degenerate (d + 1), y x = f.app _ x)
    (hi : ∀ a, y (i.app _ a) = f.app _ (i.app _ a)) :
    ∃ h : (skeletonOfMono i (d + 2) : SSet) ⟶ K,
      r i (d + 1) ≫ h = (skeletonOfMono i (d + 1)).ι ≫ f ∧
      ∀ x, h.app _ (skeletonSimplex i x) = y x := by
  obtain ⟨h, e, hn⟩ := exists_attach_faces (d := d)
    ((skeletonOfMono i (d + 1)).ι ≫ f) (fun a ↦ y a.simplex)
    (fun a j ↦ (hy _ _).trans (SSet.δ_naturality_apply f j a.simplex).symm)
  have hfixed (x : B _⦋d + 1⦌) (hx : x ∈ (skeletonOfMono i (d + 1)).obj _) :
      h.app _ (skeletonSimplex i x) = f.app _ x :=
    congrArg (fun g : (skeletonOfMono i (d + 1) : SSet) ⟶ K ↦ g.app _ ⟨x, hx⟩) e
  refine ⟨h, e, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.range (i.app _)
  · obtain ⟨a, rfl⟩ := hx
    exact (hfixed _ (Or.inl (Set.mem_range_self a))).trans (hi a).symm
  by_cases hx' : x ∈ B.nonDegenerate (d + 1)
  · exact hn ⟨x, hx', hx⟩
  have hdeg := (B.mem_degenerate_iff_notMem_nonDegenerate x).mpr hx'
  refine (hfixed x ?_).trans (hd x hdeg).symm
  rw [B.degenerate_eq_iUnion_range_σ] at hdeg
  obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hdeg
  exact (skeletonOfMono i (d + 1)).map (SimplexCategory.σ j).op (skeletonSimplex i z).property

end EtaleHomotopy.Whitehead

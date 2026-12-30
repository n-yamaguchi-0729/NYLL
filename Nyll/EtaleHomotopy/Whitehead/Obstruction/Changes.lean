/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Modify

/-!
# The normalized difference cochain

Two maps agreeing one degree below the cutoff have a normalized
difference cochain. Its differential is the alternating sum of the
face differences transported to the same initial vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

variable {k : ℕ} {Z : TopCat.{u}} {A B : SSet.{u}}
  (b b' : B ⟶ layer k Z) (h : ∀ t : B _⦋k + 1⦌, b.app _ t = b'.app _ t)

include h in
theorem sameBoundary_of_agree (t : B _⦋k + 2⦌) :
    SameBoundary (b.app _ t) (b'.app _ t) := by
  intro j
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, h]

include h in
theorem sameIntersections_of_agree (x : B _⦋k + 3⦌) :
    SameIntersections (b.app _ x) (b'.app _ x) := by
  intro j
  rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
  exact sameBoundary_of_agree b b' h _

theorem faceDifference_degenerate (t : B _⦋k + 2⦌) (ht : t ∈ B.degenerate (k + 2)) :
    faceDifference (sameBoundary_of_agree b b' h t) = 0 := by
  have he : b.app _ t = b'.app _ t := by
    rw [B.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at ht
    obtain ⟨i, s, rfl⟩ := ht
    rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply, h]
  suffices ∀ p : SameBoundary (b.app _ t) (b'.app _ t), faceDifference p = 0 from
    this (sameBoundary_of_agree b b' h t)
  rw [← he]
  exact fun _ ↦ faceDifference_refl _

/-- The first map minus the second map on the retained faces. -/
def changes : ((coefficients k Z).pullback b).normalizedCochains.X (k + 2) :=
  ((coefficients k Z).pullback b).normalizedOfValues
    (fun t ↦ faceDifference (sameBoundary_of_agree b b' h t)) (faceDifference_degenerate b b' h)

theorem normalizedEval_changes (t : B _⦋k + 2⦌) :
    ((coefficients k Z).pullback b).normalizedEval t (changes b b' h) =
      faceDifference (sameBoundary_of_agree b b' h t) :=
  ((coefficients k Z).pullback b).normalizedEval_ofValues _ _ t

theorem changes_self : changes b b (fun _ ↦ rfl) = 0 := by
  let L := (coefficients k Z).pullback b
  refine L.normalizedEval_ext fun t ↦ ?_
  exact (normalizedEval_changes b b (fun _ ↦ rfl) t).trans
    ((faceDifference_refl _).trans (map_zero (L.normalizedEval t)).symm)

private theorem transport_faceDifference {x y : layer k Z _⦋k + 3⦌}
    (e : SameIntersections x y) (j : Fin (k + 4)) {v w : layer k Z _⦋k + 2⦌}
    (p : SameBoundary v w) (hv : (layer k Z).δ j x = v) (hw : (layer k Z).δ j y = w) :
    (coefficients k Z).transport (SimplexCategory.δ j) (y := x) hv (faceDifference p) =
      (coefficients k Z).transport (SimplexCategory.δ j) (y := x) rfl
        (faceDifference (e j)) := by
  subst v
  subst w
  rfl

theorem normalizedEval_d_changes (x : B _⦋k + 3⦌) :
    ((coefficients k Z).pullback b).normalizedEval x
      ((((coefficients k Z).pullback b).normalizedCochains.d _ (k + 3)) (changes b b' h)) =
      ∑ j : Fin (k + 4), (-1 : ℤ) ^ j.val •
        (coefficients k Z).transport (SimplexCategory.δ j) (y := b.app _ x) rfl
          (faceDifference (sameIntersections_of_agree b b' h x j)) := by
  rw [LocalSystem.normalizedEval_d]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normalizedEval_changes]
  exact congrArg ((-1 : ℤ) ^ j.val • ·) (transport_faceDifference
    (sameIntersections_of_agree b b' h x) j (sameBoundary_of_agree b b' h (B.δ j x))
      (SSet.δ_naturality_apply b j x).symm (SSet.δ_naturality_apply b' j x).symm)

/-- Every relative normalized cochain is the difference from a map
agreeing on the subspace and in the preceding dimension. -/
theorem modify_changes (i : A ⟶ B) (b : B ⟶ layer k Z)
    (c : ((coefficients k Z).pullback b).normalizedCochains.X (k + 2))
    (hc : (((coefficients k Z).pullback b).restrictNormalized i).f _ c = 0) :
    ∃ b' : B ⟶ layer k Z, i ≫ b' = i ≫ b ∧ ∃ h, changes b b' h = c := by
  obtain ⟨g, hg, e, he⟩ := modify_by_cochain i b c hc
  refine ⟨g, hg, e, ((coefficients k Z).pullback b).normalizedEval_ext fun s ↦ ?_⟩
  obtain ⟨_, hd⟩ := he s
  exact (normalizedEval_changes b g e s).trans hd

end EtaleHomotopy.Whitehead.Obstruction

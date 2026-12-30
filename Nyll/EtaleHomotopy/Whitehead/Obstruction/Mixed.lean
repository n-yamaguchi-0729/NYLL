/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.MixedHorn

/-!
# Comparing consecutive mixed fillers

All faces of each mixed filler, including the unspecified face, agree
with the first simplex on their boundaries. Two consecutive choices
can differ only on the two adjacent faces being exchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}} {x y : layer k Z _⦋k + 3⦌}

/-- A mixed filler recovers every codimension-two intersection. -/
theorem mixed_intersections (e : SameIntersections x y) (i : Fin (k + 4)) :
    SameIntersections x ((includeSingular k Z).app _ (mixed e i)) := by
  have h (j : Fin (k + 4)) (hj : j ≠ i) :
      SameBoundary ((layer k Z).δ j x)
        ((layer k Z).δ j ((includeSingular k Z).app _ (mixed e i))) := by
    rw [← SSet.δ_naturality_apply]
    rcases lt_or_gt_of_ne hj with he | he
    · rw [mixed_lt e i j he, include_actual]
      exact e j
    · rw [mixed_gt e i j he, include_actual]
      exact fun _ ↦ rfl
  intro j
  obtain rfl | hj := eq_or_ne j i
  · exact sameBoundary_of_horn j h
  · exact h j hj

/-- Every face of a mixed filler has the required boundary, including
the face that was absent in the horn. -/
theorem mixed_matching (e : SameIntersections x y) (i j : Fin (k + 4)) :
    Matching (actual ((layer k Z).δ j x)) ((S Z).δ j (mixed e i)) := by
  have h := (mixed_intersections e i j).matching
  rw [← SSet.δ_naturality_apply, actual_include] at h
  exact h

/-- Outside the adjacent pair the two mixed fillers coincide. -/
theorem mixed_rest (e : SameIntersections x y) (i : Fin (k + 3)) (j : Fin (k + 4))
    (ha : j ≠ i.castSucc) (hb : j ≠ i.succ) :
    (S Z).δ j (mixed e i.castSucc) = (S Z).δ j (mixed e i.succ) := by
  rcases lt_or_gt_of_ne ha with hj | hj
  · rw [mixed_lt e _ _ hj, mixed_lt e _ _ (lt_trans hj Fin.castSucc_lt_succ)]
  · have h : i.succ < j := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.mp hj) hb.symm
    rw [mixed_gt e _ _ hj, mixed_gt e _ _ h]

end EtaleHomotopy.Whitehead.Obstruction

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Refinement
public import Nyll.EtaleHomotopy.Fibration.PointedHypercover

/-!
# Preserving a marked lift in a bounded horizontal refinement

A prescribed lift from a quasi-compact scheme can be retained in
bidegree `(0,0)`. In particular the result applies to geometric points.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.BoundedRefinement

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}

/-- A noetherian open refinement carrying the marked lift. -/
structure PointedRefinement (U : PointedHypercover x) (N : ℕ) extends Refinement U.cover N where
  /-- A marked vertex in the restricted hypercover. -/
  lift : T ⟶ (row 0).obj 0 trivial
  /-- The new lift gives the original one. -/
  fac : lift ≫ (inclusion 0).app 0 trivial = U.lift

theorem PointedRefinement.over {U : PointedHypercover x} {N : ℕ} (R : PointedRefinement U N) :
    R.lift ≫ (R.row 0).π 0 trivial = x := by
  have hw := (R.inclusion 0).w 0 trivial
  rw [Category.comp_id] at hw
  rw [← hw, ← Category.assoc, R.fac]
  exact U.over

/-- Pointed noetherian refinement in every bounded horizontal range. -/
theorem exists_pointed_refinement [CompactSpace T] (hb : NoetherianLevels X)
    (U : PointedHypercover x) (N : ℕ) : Nonempty (PointedRefinement U N) := by
  let seed : Sets U.cover 0 N := fun s => Set.range (U.lift ≫
    (U.cover.map (SimplexCategory.const ⦋s.val⦌ ⦋0⦌ 0).op).app 0 trivial)
  obtain ⟨R, h⟩ := exists_refinement_containing hb seed
    (fun _ => isCompact_range (Scheme.Hom.continuous _))
  have h0 : Set.range U.lift ⊆ Set.range ((R.inclusion 0).app 0 trivial) := by
    have hs := h 0
    change Set.range (U.lift ≫ (U.cover.map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app 0 trivial) ⊆ _ at hs
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      U.cover.map_id] at hs
    exact hs
  let j := (R.inclusion 0).app 0 trivial
  exact ⟨⟨R, IsOpenImmersion.lift j U.lift h0, IsOpenImmersion.lift_fac j U.lift h0⟩⟩

end EtaleHomotopy.BoundedRefinement

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Perturbation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.CopiesNeighborhood
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Neighborhood

/-!
# Displacing the centers of a family of cells

A single coordinate map controls every summand of the attaching
space. Both the map and the deformation are constant on each
attaching fiber, so that they can be glued to the old space.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Higher

open Cell

/-- Coordinate data allowing the simultaneous avoidance of cell centers. -/
structure Centers (m : ℕ) {A B : TopCat.{u}} (f : A ⟶ B) (U : Set B) where
  /-- Coordinates supported away from the attaching locus. -/
  read : C(B, Fin m → ℝ)
  /-- The attaching locus has zero coordinates. -/
  read_zero : ∀ a, read (f a) = 0
  /-- Vary each point by a small vector. -/
  vary : C(B × SmallVector m × I, B)
  /-- The deformation starts at the original point. -/
  zero : ∀ x v, vary (x, v, 0) = x
  /-- The attaching locus stays fixed. -/
  fixed : ∀ a v t, vary (f a, v, t) = f a
  /-- A nonvanishing perturbed coordinate map guarantees avoidance. -/
  avoid : ∀ x v, read x + v.val ≠ 0 → vary (x, v, 1) ∈ U

/-- The coordinate data for a single realized simplex. -/
def simplexCenters (m : ℕ) :
    Centers m (inclusion.{u} m) (neighborhoodDeformation m).U := by
  have hr (a : shell.{u} m) : coords m (inclusion m a) ∈ rim m := by
    have h : inclusion m a ∈ Set.range (inclusion m) := Set.mem_range_self _
    rw [range_inclusion] at h
    exact h
  refine {
    read := ⟨fun x ↦ chart (coords m x), continuous_chart.comp (coords m).continuous⟩
    read_zero := fun a ↦ chart_zero (hr a)
    vary := ⟨fun z ↦ (coords m).symm (move (coords m z.1) z.2.1 z.2.2),
      (coords m).symm.continuous.comp (continuous_move
        ((coords m).continuous.comp continuous_fst) (continuous_fst.comp continuous_snd)
          (continuous_snd.comp continuous_snd))⟩
    zero := ?_
    fixed := ?_
    avoid := ?_ }
  · intro x v
    change (coords m).symm (move (coords m x) v 0) = x
    rw [move_zero, Homeomorph.symm_apply_apply]
  · intro a v t
    change (coords m).symm (move (coords m (inclusion m a)) v t) = inclusion m a
    rw [move_fixed (hr a), Homeomorph.symm_apply_apply]
  · intro x v h
    change coords m ((coords m).symm (move (coords m x) v 1)) ∈ punctured m
    rw [Homeomorph.apply_symm_apply]
    exact move_mem h

variable {m : ℕ} (J : Type u) {A B : SSet.{u}} (t : A ⟶ B)
  (H : NeighborhoodDeformation (SSet.toTop.map t))
  (C : Centers m (SSet.toTop.map t) H.U)

/-- Perturb the simplex in each summand separately, preserving its index. -/
def varyCopies : C(|sum J B| × SmallVector m × I, |sum J B|) where
  toFun z := (realizedIso J B).inv (((realizedIso J B).hom z.1).1,
    C.vary (((realizedIso J B).hom z.1).2, z.2))
  continuous_toFun := by fun_prop

/-- Simultaneous coordinate data for an arbitrary coproduct. -/
def copiesCenters :
    Centers m (SSet.toTop.map (sumMap J t)) (copiesNeighborhood J t H).U := by
  let e := TopCat.homeoOfIso (realizedIso J B)
  let j := SSet.toTop.map (sumMap J t)
  have hr (a : |sum J A|) : (e (j a)).2 ∈ Set.range (SSet.toTop.map t) :=
    (copy_range J t (j a)).mp (Set.mem_range_self _)
  refine {
    read := ⟨fun x ↦ C.read (e x).2, C.read.continuous.comp (continuous_snd.comp e.continuous)⟩
    read_zero := ?_
    vary := varyCopies J t H C
    zero := ?_
    fixed := ?_
    avoid := ?_ }
  · intro a
    obtain ⟨b, hb⟩ := hr a
    change C.read (e (j a)).2 = 0
    rw [← hb, C.read_zero]
  · intro x v
    change e.symm ((e x).1, C.vary ((e x).2, v, 0)) = x
    rw [C.zero]
    exact e.symm_apply_apply x
  · intro a v s
    obtain ⟨b, hb⟩ := hr a
    change e.symm ((e (j a)).1, C.vary ((e (j a)).2, v, s)) = j a
    rw [← hb, C.fixed, hb]
    exact e.symm_apply_apply (j a)
  · intro x v h
    change (e (e.symm ((e x).1, C.vary ((e x).2, v, 1)))).2 ∈ H.U
    rw [Homeomorph.apply_symm_apply]
    exact C.avoid _ _ h

end EtaleHomotopy.Higher

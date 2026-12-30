/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.BoundaryHomotopy
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Homeomorphism
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Extension

/-!
# Collapsing the side faces of a disk

Deform the cubical disk through maps of pairs until every face except
the top one maps to the origin. Two fillings with a common boundary
can then be joined across the top face to give a based cube.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial unitInterval

namespace EtaleHomotopy.Difference

open CellLift Cell

variable {n : ℕ} [NeZero n]

/-- Faces of the cubical disk complementary to the top face. -/
def lateral (n : ℕ) [NeZero n] : Set (Box n) :=
  {z | z 0 = 0 ∨ ∃ i : Fin n, i ≠ 0 ∧ (z i = 0 ∨ z i = 1)}

/-- A homotopy of the disk through maps of pairs, ending in a map
constant on the lateral faces. -/
structure Folding (n : ℕ) [NeZero n] where
  /-- The final map. -/
  fold : C(Box n, Box n)
  /-- The deformation. -/
  H : (ContinuousMap.id _).Homotopy fold
  /-- The boundary stays on the boundary. -/
  mem : ∀ t z, z ∈ Cube.boundary (Fin n) → H (t, z) ∈ Cube.boundary (Fin n)
  /-- The lateral faces collapse to the origin. -/
  side : ∀ z, z ∈ lateral n → fold z = 0

private theorem lateral_mem {k : ℕ} (z : Surface k) (hz : z.val ∈ lateral (k + 1)) :
    z ∈ Surface.side k := by
  rcases hz with h | ⟨i, hi, he⟩
  · exact Or.inl h
  · right
    revert hi he
    refine Fin.cases ?_ (fun j _ h ↦ ⟨j, h⟩) i
    exact fun h ↦ (h rfl).elim

theorem nonempty_folding (n : ℕ) [NeZero n] : Nonempty (Folding n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    let D := disk.{0} (k + 1)
    let B := boundary.{0} (k + 1)
    let T := Surface.homotopy (n := k)
    let H : C(shell.{0} (k + 1), C(I, Box (k + 1))) := ContinuousMap.curry
      ⟨fun w ↦ (T (w.2, B.symm w.1)).val, by fun_prop⟩
    have h (a) : H a 0 = D.symm (inclusion (k + 1) a) := by
      have he : D (B.symm a).val = inclusion (k + 1) a :=
        (boundary_spec (B.symm a)).symm.trans (congrArg _ (B.apply_symm_apply a))
      exact (congrArg Subtype.val (T.apply_zero _)).trans
        ((D.symm_apply_apply _).symm.trans (congrArg D.symm he))
    obtain ⟨G, hG, hG'⟩ := CW.extend (∂Δ[k + 1]).ι (Z := TopCat.of (Box (k + 1)))
      D.symm.toContinuousMap H h
    have ht (t : I) (z : Surface k) : G (D z.val) t = (T (t, z)).val := by
      have e : D z.val = inclusion (k + 1) (B z) := (boundary_spec _).symm
      rw [e, hG']
      exact congrArg (fun u ↦ (T (t, u)).val) (B.symm_apply_apply z)
    refine ⟨{
      fold := ⟨fun z ↦ G (D z) 1, by fun_prop⟩
      H := {
        toFun := fun w ↦ G (D w.2) w.1
        continuous_toFun := by fun_prop
        map_zero_left := fun z ↦ (hG _).trans (D.symm_apply_apply z)
        map_one_left := fun _ ↦ rfl }
      mem := fun t z hz ↦ (ht t ⟨z, hz⟩).symm ▸ (T (t, ⟨z, hz⟩)).property
      side := ?_ }⟩
    intro z hz
    have hb : z ∈ Surface k := by
      rcases hz with h | ⟨i, _, h⟩
      · exact ⟨0, Or.inl h⟩
      · exact ⟨i, h⟩
    let a : Surface k := ⟨z, hb⟩
    have hs : Surface.collapse a = Surface.origin k :=
      Surface.squash_side (lateral_mem a hz)
    exact (ht 1 a).trans ((congrArg Subtype.val ((T.apply_one _).trans hs)).trans
      (Surface.join_head (0 : Box (k + 1))))

/-- Fix one such deformation in each positive dimension. -/
def folding (n : ℕ) [NeZero n] : Folding n := (nonempty_folding n).some

theorem fold_boundary {z : Box n} (hz : z ∈ Cube.boundary (Fin n)) :
    (folding n).fold z ∈ Cube.boundary (Fin n) :=
  ((folding n).H.apply_one z) ▸ (folding n).mem 1 z hz

end EtaleHomotopy.Difference

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Index

/-! # Finite-index bounds for the image of an intersection -/

public section

namespace ProCGroups.FiniteAlgebra

variable {G H : Type*} [Group G] [Group H] [Finite H]

/-- Intersecting with a finite-index subgroup loses at most that index in
any finite group image. No normality of the finite-index subgroup is needed. -/
theorem card_map_le_index_mul_card_map_inf (P U : Subgroup G)
    (hU : U.index ≠ 0) (f : G →* H) :
    Nat.card (P.map f) ≤ U.index * Nat.card ((P ⊓ U).map f) := by
  have hUrel : U.relIndex P ≠ 0 := fun h => hU (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  have hKrel : f.ker.relIndex (U ⊓ P) ≠ 0 := by
    rw [Subgroup.relIndex_ker]
    exact Nat.ne_of_gt Nat.card_pos
  have hBoth : (f.ker ⊓ U).relIndex P ≠ 0 := by
    rw [← Subgroup.relIndex_inf_mul_relIndex]
    exact mul_ne_zero hKrel hUrel
  have hUle : U.relIndex P ≤ U.index := by
    have hTop : U.relIndex ⊤ ≠ 0 := by rwa [Subgroup.relIndex_top_right]
    simpa only [Subgroup.relIndex_top_right] using
      (Subgroup.relIndex_le_of_le_right (H := U) (K := P) (L := ⊤) le_top hTop)
  calc
    Nat.card (P.map f) = f.ker.relIndex P := (Subgroup.relIndex_ker P f).symm
    _ ≤ (f.ker ⊓ U).relIndex P := Subgroup.relIndex_le_of_le_left inf_le_left hBoth
    _ = f.ker.relIndex (U ⊓ P) * U.relIndex P :=
      (Subgroup.relIndex_inf_mul_relIndex f.ker U P).symm
    _ ≤ Nat.card ((P ⊓ U).map f) * U.index := by
      rw [Subgroup.relIndex_ker, inf_comm U P]
      exact Nat.mul_le_mul_left _ hUle
    _ = U.index * Nat.card ((P ⊓ U).map f) := Nat.mul_comm _ _

end ProCGroups.FiniteAlgebra

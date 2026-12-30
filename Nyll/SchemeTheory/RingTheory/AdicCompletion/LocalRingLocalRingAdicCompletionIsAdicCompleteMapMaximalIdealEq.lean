/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.AdicCompletionLocalRing

/-! Completeness for the extended maximal ideal. -/

@[expose] public section

universe u

open IsLocalRing in
/-- Completion at the maximal ideal is local and complete, with the extended
maximal ideal. Every residue class in the completion comes from the base ring. -/
theorem IsLocalRing.exists_isLocalRing_adicCompletion_isAdicComplete_map_maximalIdeal_eq
    (O : Type u) [CommRing O] [IsNoetherianRing O] [IsLocalRing O] :
    ∃ (_ : IsLocalRing (AdicCompletion (maximalIdeal O) O))
      (_ : IsLocalHom (algebraMap O (AdicCompletion (maximalIdeal O) O))),
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal O) O)) (AdicCompletion
        (maximalIdeal O) O) ∧
      Ideal.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) (maximalIdeal O) =
        maximalIdeal (AdicCompletion (maximalIdeal O) O) ∧
      ∀ x : AdicCompletion (maximalIdeal O) O, ∃ o : O,
        x - algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈ maximalIdeal (AdicCompletion
          (maximalIdeal O) O) := by
  have hmap := AdicCompletion.maximalIdeal_eq_map (R := O)
  refine ⟨inferInstance, inferInstance, inferInstance, hmap.symm, fun x => ?_⟩
  obtain ⟨o, y, hy, rfl⟩ := AdicCompletion.exists_eq_algebraMap_add (maximalIdeal O)
    (maximalIdeal O).fg_of_isNoetherianRing 1 x
  refine ⟨o, ?_⟩
  simpa only [add_sub_cancel_left, hmap, pow_one] using hy

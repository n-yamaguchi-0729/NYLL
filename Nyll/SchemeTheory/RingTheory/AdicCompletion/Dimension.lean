/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection

/-! Dimension formulas. -/

@[expose] public section

open IsLocalRing in
/-- Completion at the maximal ideal preserves the Krull dimension of a Noetherian local ring. -/
theorem IsLocalRing.ringKrullDim_adicCompletion_maximalIdeal_eq
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = ringKrullDim R := by
  let B := AdicCompletion (maximalIdeal R) R
  let : Module.Flat R B := AdicCompletion.flat_of_isNoetherian (maximalIdeal R)
  let : (maximalIdeal B).LiesOver (maximalIdeal R) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap R B)).symm⟩
  have hmap : maximalIdeal B = (maximalIdeal R).map (algebraMap R B) :=
    AdicCompletion.maximalIdeal_eq_map (R := R)
  let : Nontrivial (B ⧸ (maximalIdeal R).map (algebraMap R B)) :=
    Ideal.Quotient.nontrivial_iff.mpr (hmap ▸ (maximalIdeal.isMaximal B).ne_top)
  have hFibre : (maximalIdeal B).map
      (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R B))) = ⊥ := by
    rw [← hmap, Ideal.map_quotient_self]
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal B)
  rw [hFibre, Ideal.height_bot, add_zero] at h
  change ringKrullDim B = ringKrullDim R
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)]
  exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) h

theorem IsLocalRing.two_le_ringKrullDim_adicCompletion_of_two_le
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (h : 2 ≤ ringKrullDim R) :
    2 ≤ ringKrullDim (AdicCompletion (IsLocalRing.maximalIdeal R) R) :=
  (IsLocalRing.ringKrullDim_adicCompletion_maximalIdeal_eq R).symm ▸ h

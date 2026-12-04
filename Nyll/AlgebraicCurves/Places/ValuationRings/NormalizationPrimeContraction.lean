/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.SchemeTheory.AbhyankarLemma.Geometry.Normalization.Inertia

/-! # Contract the actual centre in the normalization to the auxiliary place -/

@[expose] public section

noncomputable section

open AlgebraicCurve TameAbhyankar.SGA1

namespace AlgebraicCurve.Place

/-- The centre of the restricted place is literally the contraction of the
centre of the original place to the intermediate normalization. -/
theorem normalizationLowerPrime_fiberCenter_eq
    {k F E : Type*} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (N : IntermediateField F E) [Algebra k N] [IsScalarTower k F N] [IsScalarTower k N E]
    [FiniteDimensional F E] [FiniteDimensional F N] [FiniteDimensional N E]
    [Algebra.IsSeparable F E] [Algebra.IsSeparable F N]
    (v : Place k F) (w : Place k E) (hw : w.restrict F = v)
    (hwN : (w.restrict N).restrict F = v) :
    let : Algebra v.toValuationSubring N := Algebra.ofSubsemiring v.toValuationSubring
    let : Algebra v.toValuationSubring E := Algebra.ofSubsemiring v.toValuationSubring
    let : IsScalarTower v.toValuationSubring N E :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        IsScalarTower.algebraMap_apply F N E (algebraMap v.toValuationSubring F a)
    normalizationLowerPrime (V := v.toValuationSubring) (K := F) (E := E) N
        (fiberCenter E v hw).asIdeal =
      (fiberCenter N v hwN).asIdeal := by
  intro hVN hVE hTower
  let f := normalizationMap (V := v.toValuationSubring) (K := F) (E := E) N
  ext a
  change f a ∈ (fiberCenter E v hw).asIdeal ↔ a ∈ (fiberCenter N v hwN).asIdeal
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, Ideal.zero_mem]
  have haf : f a ≠ 0 := by
    intro hf
    apply ha
    apply Subtype.ext
    apply (algebraMap N E).injective
    change ((f a : integralClosure v.toValuationSubring E) : E) =
      ((0 : integralClosure v.toValuationSubring E) : E)
    exact congrArg (fun z : integralClosure v.toValuationSubring E ↦ (z : E)) hf
  rw [mem_fiberCenter_iff_ord_pos hw haf, mem_fiberCenter_iff_ord_pos hwN ha]
  change 0 < w.ord (algebraMap N E (a : N)) ↔ 0 < (w.restrict N).ord (a : N)
  rw [w.ord_restrict]
  exact mul_pos_iff_of_pos_left (Int.natCast_pos.mpr (w.ramificationIndex_pos (F := N)))

end AlgebraicCurve.Place

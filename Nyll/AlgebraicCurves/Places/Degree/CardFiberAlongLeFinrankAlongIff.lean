module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.FundamentalIdentityAlong

/-!
# Place card fiber Along le finrank Along and iff
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_card_fiberAlong_le_finrankAlong_and_iff
attribute [-instance]
  AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.card_fiberAlong_le_finrankAlong_and_iff
    {K F F' : Type*} [Field K] [IsAlgClosed K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K F'] [Algebra.EssFiniteType K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ) (hsep : SeparableAlong
      K φ)
    (P : Place K F) :
    (Place.fiberAlong φ hφ P).card ≤ finrankAlong K φ ∧
      ((Place.fiberAlong φ hφ P).card = finrankAlong K φ ↔
        ∀ W ∈ Place.fiberAlong φ hφ P, W.ramificationIndexAlong φ = 1) := by
  let S := Place.fiberAlong φ hφ P
  let e := Place.ramificationIndexAlong φ
  have total : (∑ w ∈ S, e w) = finrankAlong K φ := by
    let := algebraAlong φ
    have := isScalarTower_along φ
    have := isIntegral_along φ hφ
    have : FundamentalIdentity K F F' := fundamentalIdentityAlong φ hφ hfin hsep
    have balance := FundamentalIdentity.sum_ramificationIndex_mul_deg
      (K := K) (F := F) (F' := F') P
    simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at balance
    change ∑ w ∈ P.fiber F', w.ramificationIndex F = Module.finrank F F'
    exact_mod_cast balance
  have positive (w : Place K F') : 1 ≤ e w := Place.one_le_ramificationIndexAlong φ hφ w
  have split : finrankAlong K φ = S.card + ∑ w ∈ S, (e w - 1) := by
    calc
      _ = ∑ w ∈ S, (1 + (e w - 1)) := by
        rw [← total]
        exact Finset.sum_congr rfl fun w _ => (Nat.add_sub_of_le (positive w)).symm
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones]
  change S.card ≤ finrankAlong K φ ∧
    (S.card = finrankAlong K φ ↔ ∀ w ∈ S, e w = 1)
  rw [split]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  constructor
  · intro h w hw
    have zero : (∑ v ∈ S, (e v - 1)) = 0 :=
      Nat.add_left_cancel (h.symm.trans (Nat.add_zero _).symm)
    have each : ∀ v ∈ S, e v - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => Nat.zero_le (e v - 1))).mp zero
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (each w hw)) (positive w)
  · intro h
    have each : ∀ w ∈ S, e w - 1 = 0 := fun w hw => by rw [h w hw, Nat.sub_self]
    simp only [Finset.sum_eq_zero each, Nat.add_zero]

end AlgebraicCurves.Places.Proofs.Place_card_fiberAlong_le_finrankAlong_and_iff
end ProofImplementation

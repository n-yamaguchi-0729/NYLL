/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import StacksFrontier.RingTheory.DiscreteValuationRing.UnramifiedIffEtaleIntegralClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import Mathlib.FieldTheory.Perfect

/-!
# Étale normalization from original unramified places

The original place/prime correspondence identifies the ramification index
at every maximal ideal of the integral closure. A perfect original residue
field supplies residue separability, so the established DVR criterion
makes that same integral closure étale.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Place

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- If the original place has perfect residue field and every extending
place has ramification index one, its actual integral closure is étale. -/
theorem integralClosure_etale_of_ramificationIndex_eq_one
    (v : Place k K) [PerfectField v.ResidueField]
    (he : ∀ w : Place k L, w.restrict K = v → w.ramificationIndex K = 1) :
    Algebra.Etale v.toValuationSubring (integralClosureAt L v) := by
  let R := v.toValuationSubring
  let B := integralClosureAt L v
  apply (IsDiscreteValuationRing.isUnramifiedWithRespectTo_iff_etale_integralClosure
    R K L B).mp
  intro P hP hOver
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  let k₀ := IsLocalRing.ResidueField R
  let : Field (B ⧸ P) := Ideal.Quotient.field P
  let : Algebra k₀ (B ⧸ P) := Ideal.Quotient.algebraOfLiesOver P (IsLocalRing.maximalIdeal R)
  have : IsScalarTower R k₀ (B ⧸ P) :=
    Ideal.Quotient.isScalarTower_of_liesOver R P (IsLocalRing.maximalIdeal R)
  have : Module.Finite k₀ (B ⧸ P) := Module.Finite.of_restrictScalars_finite R k₀ (B ⧸ P)
  have : PerfectField k₀ := (inferInstance : PerfectField v.ResidueField)
  have : Algebra.IsAlgebraic k₀ (B ⧸ P) := Algebra.IsAlgebraic.of_finite k₀ (B ⧸ P)
  have hsep : Algebra.IsSeparable k₀ (B ⧸ P) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  refine ⟨?_, hsep⟩
  have hPne : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) P
  let Q : IsDedekindDomain.HeightOneSpectrum B := ⟨P, inferInstance, hPne⟩
  have hw := restrict_placeOfPrime (F' := L) (v := v) Q
  have hindex := ramificationIndex_eq_ramificationIdx_fiberCenter v hw
  rw [fiberCenter_placeOfPrime] at hindex
  change (placeOfPrime Q).ramificationIndex K =
    P.ramificationIdx R at hindex
  rw [← hindex]
  exact he (placeOfPrime Q) hw

end AlgebraicCurve.Place

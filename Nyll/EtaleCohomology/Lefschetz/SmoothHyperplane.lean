/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.AmpleClass
public import Nyll.EtaleCohomology.Lefschetz.SmoothDivisor
public import Nyll.EtaleCohomology.Lefschetz.Curve

/-!
# The outer Lefschetz isomorphisms and the top power of the ample class

A smooth member of a high power of the given bundle reduces both
dimension and exponent by one. The degree of the source is unchanged.
Iterating in degree zero ends on a curve, so the top-power result
uses no theorem about monodromy or weights.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [IsIntegral X]

/-- Reduction in any exponent at least two, for the original ample bundle.
The dimension hypothesis is on the section. -/
theorem bijective_lefschetzMap_succ_of_isAmple (m i : ℕ) (hi : i ≤ m) (hi' : 0 < i)
    (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension (m + 1) p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    (ih : ∀ {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [IsProper q]
      [SmoothOfRelativeDimension m q] {N : Y.Modules} (hN : IsInvertible N),
      @IsAmple Y N hN.stacksLine →
        Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass q ℓ hℓ hN) m i hi)) :
    Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL)
      (m + 1) (i + 1) (Nat.succ_le_succ hi)) := by
  obtain ⟨d, hd, h⟩ := exists_smooth_integral_section_of_isAmple p m (hi'.trans_le hi) hL ha
  obtain ⟨M, hM', s, ⟨e⟩, hs, hy, hdim⟩ := h d le_rfl
  have hM : IsInvertible M := (isLocallyFreeOfRank_one_iff_isInvertible _).mp
    (IsLocallyFreeOfRank.of_iso e ((isLocallyFreeOfRank_one_iff_isInvertible _).mpr
      (hL.tensorPow d)))
  let j := (@AlgebraicGeometry.zeroScheme X M hM' s).subschemeι
  have hA := hL.isAmple_of_iso_tensorPow ha hd hM e
  obtain ⟨U, hU, hu, hz⟩ := exists_affineComplement_cycleClass_eq_zero p ℓ hℓ hM hA s hs
  have hη := rationalInvertibleModuleCycleClass_ne_zero_of_isAmple hℓ (m + 1)
    (Nat.succ_pos m) p hM hA
  apply (bijective_lefschetzMap_of_iso_tensorPow_iff hℓ p hL hM hd e _ _ _).mp
  apply (bijective_lefschetzMap_succ_iff_of_smooth_divisor hℓ p m j _ U hu hη hz hU i hi hi').mpr
  rw [rationalInvertibleModuleCycleClass_pullback]
  exact ih (j ≫ p) (hM.pullback j) (hM.isAmple_pullback_of_isClosedImmersion hA j)

/-- The top Lefschetz power is an isomorphism in every dimension over any
algebraically closed field with the coefficient prime invertible. -/
theorem bijective_lefschetzMap_top_of_isAmple (n : ℕ)
    (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    Function.Bijective
      (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL) n n le_rfl) := by
  induction n generalizing X with
  | zero => exact bijective_lefschetzMap_zero _ 0
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact bijective_lefschetzMap_of_isAmple_curve p ℓ hℓ hL ha 1 le_rfl
    apply bijective_lefschetzMap_succ_of_isAmple hℓ m m le_rfl hm p hL ha
    intro Y _ q _ _ N hN hA
    exact ih q hN hA

end EtaleCohomology.Lefschetz

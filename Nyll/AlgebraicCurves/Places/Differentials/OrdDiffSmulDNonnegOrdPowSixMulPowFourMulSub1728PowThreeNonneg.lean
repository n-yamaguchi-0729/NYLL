/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Differentials.OrdSubOneLeOrdDiffDPerfectField
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # Regularity from a weighted product of two distinct fibres

A function cannot reduce to two distinct constants. With this restriction,
the order bounds for its differential give the required integer inequality.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential

private theorem weighted_order_bound {a b g d : ℤ}
    (weight : 0 ≤ 6 * g + 4 * a + 3 * b)
    (first : a - 1 ≤ d) (second : b - 1 ≤ d)
    (disjoint : 0 < a → 0 < b → False) (regular : 0 ≤ a → 0 ≤ d) :
    0 ≤ g + d := by
  rcases lt_or_ge a 0 with neg | pos
  · omega
  have nonnegative := regular pos
  rcases eq_or_lt_of_le pos with zero | positive
  · omega
  have hb : b ≤ 0 := le_of_not_gt (disjoint positive)
  omega

theorem Place.ordDiff_smul_D_nonneg_of_ord_pow_six_mul_pow_four_mul_sub_1728_pow_three_nonneg
    {K F : Type*} [Field K] [Field F]
    [Algebra K F] (v : AlgebraicCurve.Place K F) [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (g J : F) (h1728 : (1728 : K) ≠ 0)
    (hu : 0 ≤ v.ord (g ^ 6 * J ^ 4 * (J - algebraMap K F 1728) ^ 3)) :
    0 ≤ v.ordDiff (g • KaehlerDifferential.D K F J) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  rcases eq_or_ne (g • D K F J) 0 with zero | nz
  · rw [zero]
    exact (v.ordDiff_zero_of_perfectField x).ge
  have hg : g ≠ 0 := fun h => nz (by rw [h, zero_smul])
  have hD : D K F J ≠ 0 := fun h => nz (by rw [h, smul_zero])
  let y := J - algebraMap K F 1728
  have same : D K F y = D K F J := by
    unfold y
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  have hy : D K F y ≠ 0 := same.trans_ne hD
  have power (a : F) (n : ℕ) : v.ord (a ^ n) = (n : ℤ) * v.ord a := by
    rw [← zpow_natCast, v.ord_zpow]
  have weight : 0 ≤ 6 * v.ord g + 4 * v.ord J + 3 * v.ord y := by
    have j0 : J ≠ 0 := fun e => hD (by rw [e, map_zero])
    have y0 : y ≠ 0 := fun e => hy (by rw [e, map_zero])
    change 0 ≤ v.ord (g ^ 6 * J ^ 4 * y ^ 3) at hu
    rw [v.ord_mul (mul_ne_zero (pow_ne_zero 6 hg) (pow_ne_zero 4 j0)) (pow_ne_zero 3 y0),
      v.ord_mul (pow_ne_zero 6 hg) (pow_ne_zero 4 j0), power, power, power] at hu
    exact_mod_cast hu
  rw [v.ordDiff_smul_of_perfectField x hg hD]
  apply weighted_order_bound weight (v.ord_sub_one_le_ordDiff_D_of_perfectField x hD)
  · rw [← same]
    exact v.ord_sub_one_le_ordDiff_D_of_perfectField x hy
  · intro atZero atOther
    have zero : v.HasValue J 0 := by
      rw [v.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, v.vanishesAt_iff]
      exact .inr atZero
    have other : v.HasValue J 1728 := by
      rw [v.hasValue_iff_vanishesAt_sub, v.vanishesAt_iff]
      exact .inr atOther
    exact h1728 (other.unique zero)
  · intro integral
    exact v.ord_diffCoeff_D_nonneg_of_perfectField x
      (v.ord_uniformizer) integral

end AlgebraicCurve

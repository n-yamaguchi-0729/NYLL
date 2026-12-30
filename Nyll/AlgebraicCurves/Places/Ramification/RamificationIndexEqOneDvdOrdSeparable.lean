/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Algebra.Ring.GeomSum
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqOnePowEq
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Removing a divisible order from a separable radical -/

@[expose] public section

open Polynomial IntermediateField AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.ramificationIndex_eq_one_of_forall_dvd_ord_of_isSeparable {K F
  L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {p : ℕ} [Fact p.Prime] {f : F} {α : L}
    (hf : ∀ g : F, g ^ p ≠ f)
    (hα : α ^ p = algebraMap F L f) (htop : F⟮α⟯ = ⊤)
    (hord : ∀ v : Place K F, (p : ℤ) ∣ v.ord f)
    (w : Place K L) :
    w.ramificationIndex F = 1 := by
  have prime := (Fact.out : p.Prime)
  have nonzero : f ≠ 0 := fun h => hf 0 ((zero_pow prime.ne_zero).trans h.symm)
  have rootNe : α ≠ 0 := by
    intro h
    exact (map_ne_zero (algebraMap F L)).mpr nonzero
      (hα.symm.trans (by rw [h, zero_pow prime.ne_zero]))
  -- Separability forces the prime exponent to survive in the constant field.
  have tame : (p : K) ≠ 0 := by
    have irreducible := irreducible_X_pow_sub_C_of_prime prime hf
    have minimal : X ^ p - C f = minpoly F α :=
      minpoly.eq_of_irreducible_of_monic irreducible
        (by rw [map_sub, map_pow, aeval_X, aeval_C, hα, sub_self])
        (monic_X_pow_sub_C f prime.ne_zero)
    have sep : (X ^ p - C f).Separable := by
      rw [minimal]
      exact Algebra.IsSeparable.isSeparable F α
    intro bad
    apply (separable_iff_derivative_ne_zero irreducible).mp sep
    have vanish : (p : F) = 0 := by rw [← map_natCast (algebraMap K F), bad, map_zero]
    rw [derivative_sub, derivative_X_pow, derivative_C, vanish, map_zero, zero_mul, sub_zero]
  let v := w.restrict F
  obtain ⟨π, order⟩ := v.exists_ord_eq_one
  obtain ⟨m, multiple⟩ := hord v
  have nz : π ≠ 0 := fun h => zero_ne_one (by simpa only [h, Place.ord_zero] using order)
  let d := π ^ (-m)
  have dn : d ≠ 0 := zpow_ne_zero _ nz
  let y := α * algebraMap F L d
  let u := f * d ^ p
  have regular : v.ord u = 0 := by
    rw [show u = f * d ^ p from rfl, v.ord_mul nonzero (pow_ne_zero _ dn),
      ← zpow_natCast, v.ord_zpow, multiple, show v.ord d = -m by
        rw [show d = π ^ (-m) from rfl, v.ord_zpow, order, mul_one], mul_neg, add_neg_cancel]
  have gen : Algebra.adjoin F {y} = ⊤ := by
    have alg : IsIntegral F y := IsIntegral.of_finite F y
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic alg.isAlgebraic,
      show y = α * algebraMap F L d from rfl, adjoin_simple_mul_algebraMap α d dn,
      htop, top_toSubalgebra]
  let φ := IsScalarTower.toAlgHom K F L
  have integral : φ.toRingHom.IsIntegral := fun z => IsIntegral.of_finite F z
  refine Place.ramificationIndexAlong_eq_one_of_radical_unit φ integral p tame y
    (mul_ne_zero rootNe ((map_ne_zero (algebraMap F L)).mpr dn)) ?_ u ?_ w regular
  · rw [Algebra.adjoin_singleton_eq_range_aeval] at gen
    intro x
    have mem : x ∈ (aeval y : F[X] →ₐ[F] L).range := by rw [gen]; exact Algebra.mem_top
    exact mem
  · change algebraMap F L (f * d ^ p) = (α * algebraMap F L d) ^ p
    rw [map_mul, map_pow, mul_pow, hα]

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

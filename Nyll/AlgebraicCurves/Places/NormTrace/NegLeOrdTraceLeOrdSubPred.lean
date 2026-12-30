/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.LeOrdIffMemPowFiberCenter
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Mathlib.RingTheory.DedekindDomain.Different

import Nyll.AlgebraicCurves.Places.NormTrace.TraceEqZeroOrNegAddOneLeOrdTrace

/-!
# Integral trace bounds with ramification

The order threshold 1 − e is the strict trace bound shifted by one
uniformizer. Applying the same shift after any prescribed pole allowance
proves the two bounds along an embedding. The ideal and trace-dual statements
below also record the corresponding codifferent criteria.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_neg_le_ord_trace_of_forall_le_ord_sub_pred

open _root_.AlgebraicCurve

section Generic

open nonZeroDivisors

open scoped Algebra in
theorem _root_.Algebra.trace_mem_of_mul_differentIdeal_subset
    {A K L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsFractionRing B L] [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    (h : L) (H : ∀ d ∈ differentIdeal A B, ∃ c : B, algebraMap B L c = h * algebraMap B L d) :
    ∃ a : A, algebraMap A K a = Algebra.trace K L h := by
  have inDual : h ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) := by
    rw [← inv_inv (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)),
      ← coeIdeal_differentIdeal A K L B]
    refine (FractionalIdeal.mem_inv_iff ?_).mpr ?_
    · rw [coeIdeal_differentIdeal A K L B]
      exact inv_ne_zero (FractionalIdeal.dual_ne_zero A K one_ne_zero)
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hx
      exact (FractionalIdeal.mem_one_iff B⁰).mpr (H d hd)
  rw [FractionalIdeal.mem_dual (I := (1 : FractionalIdeal B⁰ L)) one_ne_zero] at inDual
  specialize inDual 1 (FractionalIdeal.one_mem_one B⁰)
  rw [Algebra.traceForm_apply, mul_one] at inDual
  exact inDual

theorem mem_pow_ramificationIdx_sub_one_of_mem_differentIdeal
    {A K L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsFractionRing B L] [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    [Module.Finite A B]
    {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥) (P : Ideal B)
    {d : B} (hd : d ∈ differentIdeal A B) :
    d ∈ P ^ (sSup {n : ℕ | p.map (algebraMap A B) ≤ P ^ n} - 1) := by
  let S := {n : ℕ | p.map (algebraMap A B) ≤ P ^ n}
  have hz : 0 ∈ S := by
    change p.map (algebraMap A B) ≤ P ^ (0 : ℕ)
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  have he : sSup S ∈ S := by
    by_cases h : BddAbove S
    · exact Nat.sSup_mem ⟨0, hz⟩ h
    · rwa [Nat.sSup_of_not_bddAbove h]
  exact Ideal.dvd_iff_le.mp (pow_sub_one_dvd_differentIdeal_aux A K L P hp
    (Ideal.dvd_iff_le.mpr he)) hd

end Generic

open Place_trace_eq_zero_or_neg_add_one_le_ord_trace_of_forall_le_ord.TraceCeil
  (shiftedTrace)

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place
namespace TraceCodiff
open _root_.AlgebraicCurve.Place
open _root_.AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

section Core

variable {v : Place K F}

theorem sub_one_le_ord_of_mem_differentIdeal {w : Place K F'} (hw : w.restrict F = v)
    {d : integralClosureAt F' v}
    (hd : d ∈ differentIdeal v.toValuationSubring (integralClosureAt F' v)) (hd0 : d ≠ 0) :
    (w.ramificationIndex F : ℤ) - 1 ≤ w.ord (algebraMap (integralClosureAt F' v) F' d) := by
  have one : 1 ≤ w.ramificationIndex F := w.ramificationIndex_pos
  have cast : (w.ramificationIndex F : ℤ) - 1 = ((w.ramificationIndex F - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub one, Nat.cast_one]
  rw [cast, _root_.AlgebraicCurve.Place.le_ord_iff_mem_pow_fiberCenter hw hd0,
    ramificationIndex_eq_ramificationIdx_fiberCenter v hw]
  have h := (Ideal.map_eq_bot_iff_of_injective
    (algebraMap_integralClosureAt_injective (F' := F') v)).not.mpr (maximalIdeal_ne_bot v)
  have : (fiberCenter F' v hw).asIdeal.LiesOver (maximalIdeal v.toValuationSubring) :=
    fiberCenter_liesOver hw
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ h]
  exact Ideal.dvd_iff_le.mp (pow_sub_one_dvd_differentIdeal_aux _ F F' _
    (maximalIdeal_ne_bot v) (pow_multiplicity_dvd _ _)) hd

theorem trace_mem_of_forall_neg_sub_one_le_ord (v : Place K F) (h : F')
    (hh : ∀ w : Place K F', w.restrict F = v → -((w.ramificationIndex F : ℤ) - 1) ≤ w.ord h) :
    Algebra.trace F F' h ∈ v.toValuationSubring := by
  apply v.integral_iff_order.mpr
  have le (w : Place K F') (over : w.restrict F = v) :
      -((w.ramificationIndex F : ℤ) * 1) + 1 ≤ w.ord h := by
    rw [mul_one]
    have := hh w over
    omega
  rcases shiftedTrace v 1 h le with zero | bound
  · simpa only [zero, v.ord_zero] using (le_refl (0 : ℤ))
  · omega

end Core

end AlgebraicCurve.Place.TraceCodiff

end

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace TraceCodiffAlong
open _root_.AlgebraicCurve

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem main (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong k φ)
    (hsep : SeparableAlong k φ)
    (x : Place k F) (S : Finset (Place k F')) (hS : ∀ y : Place k F', y ∈ S ↔ y.restrictAlong φ hφ
      = x)
    (a : ℤ) (ha : 0 ≤ a) (g : F')
    (hg : ∀ y ∈ S, -((Place.ramificationIndexAlong φ y : ℤ) * a)
      - ((Place.ramificationIndexAlong φ y : ℤ) - 1) ≤ y.ord g) :
    let := AlgebraicCurve.algebraAlong φ
    (-a) ≤ x.ord (Algebra.trace F F' g) := by
  intro _alongAlgebra
  have := isScalarTower_along φ
  have : FiniteDimensional F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  have lower (w : Place k F') (over : w.restrict F = x) :
      -((w.ramificationIndex F : ℤ) * (a + 1)) + 1 ≤ w.ord g := by
    have original := hg w ((hS w).mpr over)
    change -((w.ramificationIndex F : ℤ) * a) - ((w.ramificationIndex F : ℤ) - 1) ≤
      w.ord g at original
    rw [mul_add, mul_one]
    omega
  rcases shiftedTrace x (a + 1) g lower with zero | bound
  · rw [zero, x.ord_zero]
    exact neg_nonpos.mpr ha
  · omega

end AlgebraicCurve.TraceCodiffAlong

theorem _root_.AlgebraicCurve.Place.neg_le_ord_trace_of_forall_le_ord_sub_pred
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsAlgClosed k]
    [IsCurveOver k F] [IsCurveOver k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong k φ) (hsep : SeparableAlong
      k φ)
    (x : Place k F) (S : Finset (Place k F')) (hS : ∀ y : Place k F', y ∈ S ↔ y.restrictAlong φ hφ
      = x)
    (a : ℤ) (ha : 0 ≤ a) (g : F')
    (hg : ∀ y ∈ S, -((Place.ramificationIndexAlong φ y : ℤ) * a) - ((Place.ramificationIndexAlong φ
      y : ℤ) - 1) ≤ y.ord g) :
    let := AlgebraicCurve.algebraAlong φ
    (-a) ≤ x.ord (Algebra.trace F F' g) :=
  AlgebraicCurve.TraceCodiffAlong.main φ hφ hfin hsep x S hS a ha g hg

theorem _root_.AlgebraicCurve.Place.neg_le_ord_trace_of_forall_le_ord
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsAlgClosed k]
    [IsCurveOver k F] [IsCurveOver k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong k φ) (hsep : SeparableAlong
      k φ)
    (x : Place k F) (S : Finset (Place k F')) (hS : ∀ y : Place k F', y ∈ S ↔ y.restrictAlong φ hφ
      = x)
    (a : ℤ) (ha : 0 ≤ a) (g : F') (hg : ∀ y ∈ S, -((Place.ramificationIndexAlong φ y : ℤ) * a) ≤
      y.ord g) :
    let := AlgebraicCurve.algebraAlong φ
    (-a) ≤ x.ord (Algebra.trace F F' g) := by
  refine AlgebraicCurve.TraceCodiffAlong.main φ hφ hfin hsep x S hS a ha g ?_
  intro w hw
  have positive : (1 : ℤ) ≤ Place.ramificationIndexAlong φ w := by
    exact_mod_cast Place.one_le_ramificationIndexAlong φ hφ w
  exact le_trans (sub_le_self _ (sub_nonneg.mpr positive)) (hg w hw)

end AlgebraicCurves.Places.Proofs.Place_neg_le_ord_trace_of_forall_le_ord_sub_pred
end ProofImplementation

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.NormalizedPolynomial
public import Nyll.SchemeTheory.RingTheory.Polynomial.MultisetLinearFactorNormalization
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr.Core
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Splits

/-!
# Splitting a fraction between the two affine charts

Induct on the exponent of the monomial in the reduction of the denominator.
A positive exponent gives an integral root reducing to zero. Removing its
linear factor reduces the exponent by one. To put the factor back in the
denominator, take the remainder of the first chart at the chosen root and
transfer that constant to the inverse chart.
-/

@[expose] public section

open IsLocalRing Polynomial
namespace ValuationSubring
open NormalizedPolynomial

variable {L : Type*} [Field L] (A : ValuationSubring L)
  {F : Type*} [Field F] [Algebra L F]

private theorem integral_root [IsAlgClosed L] {T : A[X]} {d : ℕ}
    (ht : A.valuation ((T.map A.subtype).coeff (d + 1)) = 1)
    (hzero : A.valuation ((T.map A.subtype).coeff 0) < 1) :
    ∃ a : A, T.IsRoot a := by
  let t := T.map A.subtype
  by_contra h
  have large (x : L) (hx : t.IsRoot x) : 1 < A.valuation x := by
    apply lt_of_not_ge
    intro hx'
    let a : A := ⟨x, (A.valuation_le_one_iff x).mp hx'⟩
    apply h
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change A.subtype (T.eval a) = A.subtype 0
    rw [← eval₂_at_apply, ← eval_map, map_zero]
    exact hx
  have h0 : t.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    intro he
    exact (not_lt.mpr (show A.valuation 0 ≤ 1 by rw [map_zero]; exact zero_le)) (large 0 he)
  obtain ⟨rs, hr, he⟩ := exists_eq_C_mul_prod_one_sub_of_splits A (IsAlgClosed.splits t) h0 large
  have hbound := (IsGood.multiset_prod_one_sub A rs hr).valuation_le A (d + 1)
  change A.valuation (t.coeff (d + 1)) = 1 at ht
  have hh := congrArg (fun q : L[X] ↦ q.coeff (d + 1)) he
  rw [hh, coeff_C_mul, map_mul] at ht
  have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ A.valuation (t.coeff 0) from zero_le)
  rw [mul_one, ht] at hm
  exact (not_lt.mpr hm) hzero

private theorem take_remainder {f x : F} (hf : Transcendental L f)
    (hx : IsLam A f x) (a : A) :
    ∃ b : A, ∃ z : F, IsLam A f z ∧ x = algebraMap L F b + (f - algebraMap L F a) * z := by
  obtain ⟨p, t, hp, ht, he⟩ := hx
  obtain ⟨P, rfl⟩ := hp.exists_map A
  obtain ⟨T, rfl⟩ := ACoeff.exists_map A (ht.acoeff A)
  have hu : IsUnit (T.eval a) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    obtain ⟨r, hr, hred⟩ := (map_residue_eq_monomial_iff A T 0).mp ht
    rw [← eval₂_at_apply, ← eval_map, hred, monomial_zero_left, eval_C]
    exact hr
  obtain ⟨b, hb⟩ := (show T.eval a ∣ P.eval a from hu.dvd)
  have hroot : (P - C b * T).IsRoot a := by
    change (P - C b * T).eval a = 0
    rw [eval_sub, eval_mul, eval_C, hb, mul_comm, sub_self]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hroot
  have hq : ACoeff A (Q.map A.subtype) := by
    intro n
    rw [coeff_map]
    exact (Q.coeff n).property
  have hn := aeval_ne_zero_of_isGood A hf ht
  let z := aeval f (Q.map A.subtype) / aeval f (T.map A.subtype)
  have hz : z * aeval f (T.map A.subtype) = aeval f (Q.map A.subtype) := div_mul_cancel₀ _ hn
  refine ⟨b, z, ⟨_, _, hq, ht, hz⟩, ?_⟩
  have H := congrArg (fun q : A[X] ↦ aeval f (q.map A.subtype)) hQ
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_sub, map_mul,
    aeval_C, aeval_X, ValuationSubring.subtype_apply] at H
  apply mul_right_cancel₀ hn
  rw [he, add_mul, mul_assoc, hz]
  exact (sub_eq_iff_eq_add'.mp H)

private theorem split_reduction [IsAlgClosed L] {f : F} (hf : Transcendental L f)
    {p : L[X]} (hp : ACoeff A p) (d : ℕ) (T : A[X]) {r : ResidueField A}
    (hr : r ≠ 0) (hred : T.map (residue A) = monomial d r) :
    ∃ x y : F, IsLam A f x ∧ IsLam A f⁻¹ y ∧
      (x + y) * aeval f (T.map A.subtype) = aeval f p := by
  induction d generalizing T with
  | zero =>
    have ht : IsGood A (T.map A.subtype) :=
      (map_residue_eq_monomial_iff A T 0).mpr ⟨r, hr, hred⟩
    have he := div_mul_cancel₀ (aeval f p) (aeval_ne_zero_of_isGood A hf ht)
    exact ⟨_, 0, ⟨_, _, hp, ht, he⟩, isLam_zero A _, by rw [add_zero]; exact he⟩
  | succ d ih =>
    have hcoeff := (map_residue_eq_monomial_iff A T (d + 1)).mpr ⟨r, hr, hred⟩
    obtain ⟨a, ha⟩ := integral_root A hcoeff.1 (hcoeff.2 0 (Nat.succ_ne_zero d).symm)
    have ha0 : residue A a = 0 := by
      have he := congrArg (residue A) (show T.eval a = 0 from ha)
      rw [← eval₂_at_apply, ← eval_map, hred, eval_monomial, map_zero] at he
      by_contra hn
      exact (mul_ne_zero hr (pow_ne_zero _ hn)) he
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ha
    have hq : Q.map (residue A) = monomial d r := by
      rw [hQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, ha0, C_0, sub_zero] at hred
      ext n
      rw [← coeff_X_mul, hred]
      by_cases hn : n = d
      · subst n
        rw [coeff_monomial_same, coeff_monomial_same]
      · rw [coeff_monomial_of_ne _ (mt Nat.succ.inj hn), coeff_monomial_of_ne _ hn]
    obtain ⟨x, y, hx, hy, he⟩ := ih Q hq
    obtain ⟨b, z, hz, hb⟩ := take_remainder A hf hx a
    have hfi : Transcendental L f⁻¹ := fun h ↦ hf (IsAlgebraic.inv_iff.mp h)
    have hsmall : A.valuation (a : L) < 1 :=
      (A.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp ha0)
    have hy' := IsLam.add A (isLam_algebraMap (F := F) A f⁻¹ b.property) hy
    obtain ⟨w, hw, hw'⟩ := IsLam.exists_mul_one_sub_eq A hfi hy' hsmall
    refine ⟨z, f⁻¹ * w, hz, hw.mul_self A, ?_⟩
    have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ isAlgebraic_zero)
    have hstep : (z + f⁻¹ * w) * (f - algebraMap L F a) = x + y := by
      rw [hb, add_right_comm, ← hw']
      have hlin : f⁻¹ * (f - algebraMap L F a) = 1 - algebraMap L F a * f⁻¹ := by
        rw [mul_sub, inv_mul_cancel₀ hf0, mul_comm]
      rw [add_mul, mul_comm f⁻¹ w, mul_assoc, hlin, add_comm, mul_comm z]
    rw [hQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_mul, map_sub,
      aeval_X, aeval_C, ValuationSubring.subtype_apply, ← mul_assoc, hstep, he]

/-- Split an integral fraction with monomial reduction into its two chart contributions. -/
theorem exists_aeval_div_eq_aeval_div_add_aeval_inv_div
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    (p t : L[X]) (hp : ∀ j, p.coeff j ∈ A)
    (ht : ∃ d, A.valuation (t.coeff d) = 1 ∧ ∀ j, j ≠ d → A.valuation (t.coeff j) < 1) :
    ∃ p₁ t₁ q s : L[X],
      (∀ j, p₁.coeff j ∈ A) ∧ (∀ j, q.coeff j ∈ A) ∧
      (A.valuation (t₁.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (t₁.coeff j) < 1) ∧
      (A.valuation (s.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (s.coeff j) < 1) ∧
      aeval f p / aeval f t = aeval f p₁ / aeval f t₁ + aeval f⁻¹ q / aeval f⁻¹ s := by
  obtain ⟨d, hd, hrest⟩ := ht
  have htA : ACoeff A t := acoeff_of_valuation_le A fun j ↦ by
    by_cases hj : j = d
    · exact hj.symm ▸ hd.le
    · exact (hrest j hj).le
  obtain ⟨T, rfl⟩ := htA.exists_map A
  obtain ⟨r, hr, hred⟩ := (map_residue_eq_monomial_iff A T d).mp ⟨hd, hrest⟩
  have hn : aeval f (T.map A.subtype) ≠ 0 := by
    intro h
    have hz := (map_eq_zero_iff _ (transcendental_iff_injective.mp hf)).mp h
    rw [hz, coeff_zero, map_zero] at hd
    exact zero_ne_one hd
  obtain ⟨x, y, ⟨p₁, t₁, hp₁, ht₁, hx⟩, ⟨q, s, hq, hs, hy⟩, he⟩ :=
    split_reduction A hf hp d T hr hred
  have hfi : Transcendental L f⁻¹ := fun h ↦ hf (IsAlgebraic.inv_iff.mp h)
  refine ⟨p₁, t₁, q, s, hp₁, hq, ht₁, hs, ?_⟩
  exact ((eq_div_iff hn).mpr he).symm.trans (congrArg₂ (· + ·)
    ((eq_div_iff (aeval_ne_zero_of_isGood A hf ht₁)).mpr hx)
    ((eq_div_iff (aeval_ne_zero_of_isGood A hfi hs)).mpr hy))

end ValuationSubring

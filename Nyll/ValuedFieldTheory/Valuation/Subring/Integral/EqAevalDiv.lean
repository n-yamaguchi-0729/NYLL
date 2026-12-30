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
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Finset.Max
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.PrimitiveNormalization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Valuation Subring exists eq aeval div of forall valuation Subring mem of eq sum mul
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace ValuationSubring_exists_eq_aeval_div_of_forall_valuationSubring_mem_of_eq_sum_mul

open Polynomial ValuationSubring.NormalizedPolynomial

namespace ZfSol

variable {L : Type*} [Field L] (A : ValuationSubring L)

/-- A polynomial with integral coefficients and at least one coefficient of valuation one. -/
def IsPrim (p : L[X]) : Prop :=
  (∀ j, A.valuation (p.coeff j) ≤ 1) ∧ ∃ d, A.valuation (p.coeff d) = 1

theorem IsPrim.ne_zero {p : L[X]} (hp : IsPrim A p) : p ≠ 0 := by
  rintro rfl
  obtain ⟨d, hd⟩ := hp.2
  rw [coeff_zero, map_zero] at hd
  exact zero_ne_one hd

theorem IsPrim.acoeff {p : L[X]} (hp : IsPrim A p) : ACoeff A p :=
  acoeff_of_valuation_le A hp.1

theorem IsGood.isPrim {t : L[X]} (ht : IsGood A t) : IsPrim A t :=
  ⟨ht.valuation_le A, 0, ht.1⟩

private theorem acoeff_map_subtype (p : A[X]) : ACoeff A (p.map A.subtype) := by
  intro j
  rw [coeff_map]
  exact (p.coeff j).property

private theorem isPrim_map_iff (p : A[X]) :
    IsPrim A (p.map A.subtype) ↔ p.map (IsLocalRing.residue A) ≠ 0 := by
  have hcoeff (d : ℕ) :
      A.valuation ((p.map A.subtype).coeff d) = 1 ↔
        (p.map (IsLocalRing.residue A)).coeff d ≠ 0 := by
    rw [coeff_map, coeff_map, ValuationSubring.subtype_apply,
      IsLocalRing.residue_ne_zero_iff_isUnit, A.valuation_eq_one_iff]
  constructor
  · rintro ⟨-, d, hd⟩ hz
    exact (hcoeff d).mp hd (by rw [hz, coeff_zero])
  · intro hn
    have H : ∃ d, (p.map (IsLocalRing.residue A)).coeff d ≠ 0 := by
      by_contra hh
      apply hn
      ext d
      rw [coeff_zero]
      exact not_not.mp fun hd ↦ hh ⟨d, hd⟩
    obtain ⟨d, hd⟩ := H
    exact ⟨(acoeff_map_subtype A p).valuation_le A, d, (hcoeff d).mpr hd⟩

theorem IsPrim.mul {p q : L[X]} (hp : IsPrim A p) (hq : IsPrim A q) : IsPrim A (p * q) := by
  obtain ⟨P, rfl⟩ := ACoeff.exists_map A hp.acoeff
  obtain ⟨Q, rfl⟩ := ACoeff.exists_map A hq.acoeff
  rw [← Polynomial.map_mul]
  apply (isPrim_map_iff A _).mpr
  rw [Polynomial.map_mul]
  exact mul_ne_zero ((isPrim_map_iff A P).mp hp) ((isPrim_map_iff A Q).mp hq)

theorem IsPrim.prod {ι : Type*} (s : Finset ι) (g : ι → L[X]) (hg : ∀ i ∈ s, IsPrim A (g i)) :
    IsPrim A (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGood.isPrim A (IsGood.one A)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact IsPrim.mul A (hg a (Finset.mem_insert_self _ _))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem isPrim_X_sub_C {α : L} (hα : A.valuation α ≤ 1) : IsPrim A (X - C α : L[X]) := by
  let a : A := ⟨α, A.mem_of_valuation_le_one α hα⟩
  have h : IsPrim A ((X - C a : A[X]).map A.subtype) := by
    apply (isPrim_map_iff A _).mpr
    rw [Polynomial.map_sub, map_X, map_C]
    exact X_sub_C_ne_zero _
  simpa only [Polynomial.map_sub, map_X, map_C, ValuationSubring.subtype_apply, a] using h

theorem acoeff_of_mul_isPrim {r q g : L[X]} (hq : IsPrim A q) (hg : ACoeff A g)
    (h : r * q = g) : ACoeff A r := by
  obtain rfl | hr := eq_or_ne r 0
  · exact ACoeff.zero A
  obtain ⟨R, i, hi0, hi, hR, -⟩ := A.exists_lift_with_unit_coefficient_of_ne_zero hr
  have hPrim : IsPrim A (R.map A.subtype) := by
    apply (isPrim_map_iff A R).mpr
    intro hz
    have hz' := congrArg (fun s : (IsLocalRing.ResidueField A)[X] ↦ s.coeff i) hz
    rw [coeff_map, hi, map_one, coeff_zero] at hz'
    exact one_ne_zero hz'
  have hrEq : r = C (r.coeff i) * R.map A.subtype := by
    rw [hR, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hi0, C_1, one_mul]
  obtain ⟨j, hj⟩ := (IsPrim.mul A hPrim hq).2
  have hval : A.valuation (g.coeff j) = A.valuation (r.coeff i) := by
    have hprod : g = C (r.coeff i) * (R.map A.subtype * q) :=
      h.symm.trans ((congrArg (fun p : L[X] ↦ p * q) hrEq).trans (mul_assoc _ _ _))
    rw [hprod, coeff_C_mul, map_mul, hj, mul_one]
  have hc : r.coeff i ∈ A :=
    A.mem_of_valuation_le_one _ (hval ▸ hg.valuation_le A j)
  exact hrEq ▸ ACoeff.mul A (ACoeff.C A hc) (acoeff_map_subtype A R)

theorem isPrim_one_sub_X_sub_C_mul {α : L} (hα : A.valuation α ≤ 1) {C₀ : L[X]}
    (hC : ACoeff A C₀) : IsPrim A (1 - (X - C α) * C₀) := by
  let a : A := ⟨α, A.mem_of_valuation_le_one α hα⟩
  obtain ⟨P, rfl⟩ := ACoeff.exists_map A hC
  have hPrim : IsPrim A ((1 - (X - C a) * P).map A.subtype) := by
    apply (isPrim_map_iff A _).mpr
    intro hz
    have h := congrArg (Polynomial.eval (IsLocalRing.residue A a)) hz
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_X, map_C,
      eval_sub, eval_mul, eval_one, eval_X, eval_C, sub_self, zero_mul, sub_zero, eval_zero] at h
    exact one_ne_zero h
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_X, map_C,
    ValuationSubring.subtype_apply, a] using hPrim

theorem valuation_coeff_X_sub_C_mul_lt {α : L} (hα : A.valuation α ≤ 1) {p' : L[X]}
    (hp' : ∀ j, A.valuation (p'.coeff j) < 1) (j : ℕ) :
    A.valuation (((X - C α) * p').coeff j) < 1 := by
  let a : A := ⟨α, A.mem_of_valuation_le_one α hα⟩
  obtain ⟨P, rfl⟩ := ACoeff.exists_map A (acoeff_of_valuation_le A fun n ↦ (hp' n).le)
  have hz : P.map (IsLocalRing.residue A) = 0 := by
    ext n
    rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff]
    apply (A.valuation_lt_one_iff _).mpr
    simpa only [coeff_map, ValuationSubring.subtype_apply] using hp' n
  have hzero : ((X - C a : A[X]) * P).map (IsLocalRing.residue A) = 0 := by
    rw [Polynomial.map_mul, hz, mul_zero]
  have hAt := congrArg (fun p : (IsLocalRing.ResidueField A)[X] ↦ p.coeff j) hzero
  rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff] at hAt
  have hh := (A.valuation_lt_one_iff _).mp hAt
  have heq : ((X - C a : A[X]) * P).map A.subtype = (X - C α) * P.map A.subtype := by
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, ValuationSubring.subtype_apply]
  rw [← heq, coeff_map, ValuationSubring.subtype_apply]
  exact hh

section Field

variable {F : Type*} [Field F] [Algebra L F]

omit A in
theorem aeval_ne_zero_of_ne_zero {g : F} (hg : Transcendental L g) {t : L[X]} (ht : t ≠ 0) :
    aeval g t ≠ 0 := fun h => ht (transcendental_iff_injective.mp hg (by rw [h, map_zero]))
omit A in
theorem aeval_injective {g : F} (hg : Transcendental L g) : Function.Injective (aeval g : L[X] → F)
  :=
  transcendental_iff_injective.mp hg

/-- The condition of admitting an integral polynomial fraction with a primitive denominator. -/
def IsW (f x : F) : Prop :=
  ∃ p q : L[X], ACoeff A p ∧ IsPrim A q ∧
    x * aeval f q = aeval f p

/-- The condition of admitting a primitive-denominator fraction with strictly small numerator
coefficients. -/
def IsMW (f x : F) : Prop :=
  ∃ p q : L[X], (∀ j, A.valuation (p.coeff j) < 1) ∧ IsPrim A q ∧
    x * aeval f q = aeval f p

/-- The condition of admitting a polynomial fraction whose denominator has distinguished
constant term. -/
def IsNormalizedFraction (f x : F) : Prop :=
  ∃ p t : L[X], ACoeff A p ∧ IsGood A t ∧
    x = aeval f p / aeval f t

variable (L) in
omit A in
/-- Membership in every valuation ring containing both the base field and the chosen element. -/
def InT (f y : F) : Prop :=
  ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → y ∈ V
omit A in
theorem InT.add {f x y : F} (hx : InT L f x) (hy : InT L f y) : InT L f (x + y) :=
  fun V hV hf => add_mem (hx V hV hf) (hy V hV hf)
omit A in
theorem InT.sub {f x y : F} (hx : InT L f x) (hy : InT L f y) : InT L f (x - y) :=
  fun V hV hf => sub_mem (hx V hV hf) (hy V hV hf)
omit A in
theorem InT.mul {f x y : F} (hx : InT L f x) (hy : InT L f y) : InT L f (x * y) :=
  fun V hV hf => mul_mem (hx V hV hf) (hy V hV hf)
omit A in
theorem InT.algebraMap (f : F) (c : L) : InT L f (algebraMap L F c) := fun _ hV _ => hV c
omit A in
theorem InT.self (f : F) : InT L f f := fun _ _ hf => hf
omit A in
theorem InT.aeval (f : F) (p : L[X]) : InT L f (aeval f p) := by
  intro V hV hf
  let R : Subalgebra L F := { V.toSubring with algebraMap_mem' := hV }
  have h : Algebra.adjoin L ({f} : Set F) ≤ R :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hf)
  exact h (Polynomial.aeval_mem_adjoin_singleton L f)

omit A in
theorem InT.sum {f : F} {ι : Type*} (s : Finset ι) (x : ι → F) (hx : ∀ i ∈ s, InT L f (x i)) :
    InT L f (∑ i ∈ s, x i) := fun V hV hf => sum_mem fun i hi => hx i hi V hV hf
omit A in
theorem algebraMap_mem_adjoin (f : F) (c : L) :
    algebraMap L F c ∈ IntermediateField.adjoin L ({f} : Set F) :=
  IntermediateField.algebraMap_mem _ c
omit A in
theorem self_mem_adjoin (f : F) : f ∈ IntermediateField.adjoin L ({f} : Set F) :=
  IntermediateField.mem_adjoin_simple_self L f
omit A in
theorem aeval_mem_adjoin (f : F) (p : L[X]) :
    aeval f p ∈ IntermediateField.adjoin L ({f} : Set F) := by
  have h1 : aeval f p ∈ Algebra.adjoin L ({f} : Set F) := Polynomial.aeval_mem_adjoin_singleton L f
  exact IntermediateField.algebra_adjoin_le_adjoin L _ h1
omit A in
theorem mem_adjoin_of_mul_aeval_eq {f : F} (hf : Transcendental L f) {x : F} {p q : L[X]}
    (hq : q ≠ 0) (h : x * aeval f q = aeval f p) :
    x ∈ IntermediateField.adjoin L ({f} : Set F) := by
  have hq' : aeval f q ≠ 0 := aeval_ne_zero_of_ne_zero hf hq
  have hx : x = aeval f p / aeval f q := (eq_div_iff hq').mpr h
  rw [hx]
  exact div_mem (aeval_mem_adjoin f p) (aeval_mem_adjoin f q)

end Field

end ZfSol

open ZfSol in
theorem ZfSol.caseB
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    {x : F} (hx : IsW A f x) {D P : L[X]} (hD0 : D ≠ 0)
    (hroots : ∀ ρ ∈ D.roots, 1 < A.valuation ρ) (hP : x * aeval f D = aeval f P) :
    IsNormalizedFraction A f x := by
  have hD0' : D.coeff 0 ≠ 0 := by
    intro h
    have hr : D.IsRoot 0 := by
      change D.eval 0 = 0
      rwa [← coeff_zero_eq_eval_zero]
    have hv := hroots 0 ((mem_roots hD0).mpr hr)
    rw [map_zero] at hv
    exact (not_lt_of_ge zero_le) hv
  obtain ⟨s, hs, hD⟩ := exists_eq_C_mul_prod_one_sub_of_splits A (IsAlgClosed.splits D) hD0'
    fun c hc ↦ hroots c ((mem_roots hD0).mpr hc)
  let t : L[X] := (s.map fun c ↦ 1 - C c * X).prod
  let a := D.coeff 0
  have ht : IsGood A t := IsGood.multiset_prod_one_sub A s hs
  let r := C a⁻¹ * P
  have ha : algebraMap L F a ≠ 0 := (map_ne_zero_iff _ (algebraMap L F).injective).mpr hD0'
  have hxT : x * aeval f t = aeval f r := by
    calc
      _ = algebraMap L F a⁻¹ * (x * aeval f D) := by
        rw [hD, map_mul, aeval_C, map_inv₀]
        change x * aeval f t = (algebraMap L F a)⁻¹ * (x * (algebraMap L F a * aeval f t))
        rw [mul_left_comm x, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ = _ := by
        rw [hP]
        change _ = aeval f (C a⁻¹ * P)
        rw [map_mul, aeval_C]
  obtain ⟨p, q, hp, hq, hpq⟩ := hx
  have hcross : r * q = p * t := by
    apply aeval_injective hf
    rw [map_mul (aeval f) r q, map_mul (aeval f) p t, ← hxT, ← hpq]
    ring
  exact ⟨r, t, acoeff_of_mul_isPrim A hq (ACoeff.mul A hp (ht.acoeff A)) hcross, ht,
    (eq_div_iff (aeval_ne_zero_of_isGood A hf ht)).mpr hxT⟩

open ZfSol in
private theorem simple_pole_not_small
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    {c : L} (hc : A.valuation c ≤ 1) {u : L[X]} (hu : ACoeff A u)
    {y : F} (hy : IsMW A f y) (hδ : f - algebraMap L F c ≠ 0) :
    1 / (f - algebraMap L F c) ≠ aeval f u + y := by
  intro he
  obtain ⟨P, Q, hp, hq, hPQ⟩ := hy
  let δ := f - algebraMap L F c
  change 1 / δ = _ at he
  have hyδ : 1 - δ * aeval f u = δ * y := by
    apply sub_eq_iff_eq_add.mpr
    have h := congrArg (δ * ·) he
    rw [mul_add, one_div, mul_inv_cancel₀ hδ] at h
    exact h.trans (add_comm _ _)
  let U : L[X] := X - C c
  have hU : aeval f U = δ := by rw [map_sub, aeval_X, aeval_C]
  have hpoly : (1 - U * u) * Q = U * P := by
    apply aeval_injective hf
    rw [map_mul, map_sub, map_one, map_mul, hU, hyδ, mul_assoc, hPQ, map_mul, hU]
  obtain ⟨j, hj⟩ := (IsPrim.mul A (isPrim_one_sub_X_sub_C_mul A hc hu) hq).2
  rw [hpoly] at hj
  exact (ne_of_lt (valuation_coeff_X_sub_C_mul_lt A hc hp j)) hj

open ZfSol in
theorem ZfSol.caseA
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    {ι : Type*} [Fintype ι] (z : ι → F)
    (hzT : ∀ i, InT L f (z i))
    (hzind : ∀ g : ι → F, (∀ i, g i ∈ IntermediateField.adjoin L ({f} : Set F)) →
      ∑ i, g i * z i = 0 → ∀ i, g i = 0)
    (hres : ∀ (y : F) (w : ι → F), InT L f y → (∀ i, IsW A f (w i)) → y = ∑ i, w i * z i →
      ∃ (C₁ : ι → L[X]) (μ : ι → F), (∀ i j, (C₁ i).coeff j ∈ A) ∧ (∀ i, IsMW A f (μ i)) ∧
        y = ∑ i, (aeval f (C₁ i) + μ i) * z i)
    (s : F) (w : ι → F) (hsT : InT L f s) (hs : s = ∑ i, w i * z i)
    (D : L[X]) (P : ι → L[X]) (hD0 : D ≠ 0) (hP : ∀ i, w i * aeval f D = aeval f (P i))
    {α : L} (hα : A.valuation α ≤ 1) (hroot : D.IsRoot α) :
    ∃ (D₁ : L[X]) (P₁ : ι → L[X]), D₁ ≠ 0 ∧ D₁.natDegree < D.natDegree ∧
      ∀ i, w i * aeval f D₁ = aeval f (P₁ i) := by
  classical
  let U : L[X] := X - C α
  let δ := f - algebraMap L F α
  have hU : aeval f U = δ := by rw [map_sub, aeval_X, aeval_C]
  have hδ : δ ≠ 0 := hU ▸ aeval_ne_zero_of_ne_zero hf (X_sub_C_ne_zero α)
  obtain ⟨E, hE⟩ := dvd_iff_isRoot.mpr hroot
  have hE0 : E ≠ 0 := fun h ↦ hD0 (by rw [hE, h, mul_zero])
  have hdeg : E.natDegree < D.natDegree := by
    rw [hE, natDegree_mul (X_sub_C_ne_zero α) hE0, natDegree_X_sub_C]
    omega
  let e (i : ι) := (P i).eval α
  have hdvd (i : ι) : U ∣ P i - C (e i) := X_sub_C_dvd_sub_C_eval
  choose Q hQ using hdvd
  have hDE : aeval f D = δ * aeval f E := by rw [hE, map_mul, hU]
  have hdiff (i : ι) :
      δ * (w i * aeval f E - aeval f (Q i)) = algebraMap L F (e i) := by
    have h := congrArg (aeval f) (hQ i)
    rw [map_sub, aeval_C, map_mul, hU] at h
    rw [mul_sub, mul_left_comm δ, ← hDE, hP, ← h, sub_sub_cancel]
  let y := aeval f E * s - ∑ i, aeval f (Q i) * z i
  have hyT : InT L f y :=
    InT.sub (InT.mul (InT.aeval f E) hsT)
      (InT.sum _ _ fun i _ ↦ InT.mul (InT.aeval f (Q i)) (hzT i))
  have hy : δ * y = ∑ i, algebraMap L F (e i) * z i := by
    change δ * (aeval f E * s - ∑ i, aeval f (Q i) * z i) = _
    rw [hs, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      _ = (δ * (w i * aeval f E - aeval f (Q i))) * z i := by ring
      _ = _ := by rw [hdiff]
  have hzero (i : ι) : e i = 0 := by
    by_contra hi
    obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k ↦ A.valuation (e k))
      ⟨i, Finset.mem_univ i⟩
    let a := e j
    have ha : a ≠ 0 := by
      intro h
      have hh := hmax i (Finset.mem_univ i)
      change A.valuation (e i) ≤ A.valuation a at hh
      rw [h, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hh
      exact hi hh
    let v (k : ι) := e k / a
    have hv (k : ι) : v k ∈ A := by
      apply A.mem_of_valuation_le_one
      change A.valuation (e k / a) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax k (Finset.mem_univ k)) zero_le
    have hv₀ : v j = 1 := div_self ha
    let b := algebraMap L F a⁻¹
    let w' (k : ι) := algebraMap L F (v k) / δ
    have hw' (k : ι) : IsW A f (w' k) := by
      refine ⟨C (v k), U, ACoeff.C A (hv k), isPrim_X_sub_C A hα, ?_⟩
      rw [hU, aeval_C]
      exact div_mul_cancel₀ _ hδ
    have hscale (k : ι) : algebraMap L F (v k) = b * algebraMap L F (e k) := by
      change algebraMap L F (e k / a) = _
      rw [div_eq_mul_inv, map_mul, mul_comm]
    have hsum : b * y = ∑ k, w' k * z k := by
      apply mul_left_cancel₀ hδ
      rw [mul_left_comm δ, hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← hscale, mul_comm δ (w' k)]
      congr 1
      exact (div_mul_cancel₀ (algebraMap L F (v k)) hδ).symm
    obtain ⟨C₁, m, hmC, hm, heq⟩ := hres (b * y) w'
      (InT.mul (InT.algebraMap f _) hyT) hw' hsum
    let difference (k : ι) := w' k - (aeval f (C₁ k) + m k)
    have hdifference (k : ι) : difference k ∈ IntermediateField.adjoin L ({f} : Set F) := by
      obtain ⟨P', Q', -, hQ', h'⟩ := hm k
      refine sub_mem ?_ (add_mem (aeval_mem_adjoin f _) ?_)
      · exact div_mem (algebraMap_mem_adjoin f _)
          (sub_mem (self_mem_adjoin f) (algebraMap_mem_adjoin f _))
      · exact mem_adjoin_of_mul_aeval_eq hf (IsPrim.ne_zero A hQ') h'
    have hsumzero : ∑ k, difference k * z k = 0 := by
      change (∑ k, (w' k - (aeval f (C₁ k) + m k)) * z k) = 0
      simp only [sub_mul, Finset.sum_sub_distrib, ← hsum, ← heq, sub_self]
    have hj := sub_eq_zero.mp (hzind difference hdifference hsumzero j)
    have hone : w' j = 1 / δ := by
      change algebraMap L F (v j) / δ = _
      rw [hv₀, map_one]
    exact simple_pole_not_small A hf hα (hmC j) (hm j) hδ (hone.symm.trans hj)
  refine ⟨E, Q, hE0, hdeg, fun i ↦ ?_⟩
  have h := hdiff i
  rw [hzero i, map_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hδ)

open ZfSol in
theorem ZfSol.main
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    {ι : Type*} [Fintype ι] (z : ι → F)
    (hzT : ∀ i, InT L f (z i))
    (hzind : ∀ g : ι → F, (∀ i, g i ∈ IntermediateField.adjoin L ({f} : Set F)) →
      ∑ i, g i * z i = 0 → ∀ i, g i = 0)
    (hres : ∀ (y : F) (w : ι → F), InT L f y → (∀ i, IsW A f (w i)) → y = ∑ i, w i * z i →
      ∃ (C₁ : ι → L[X]) (μ : ι → F), (∀ i j, (C₁ i).coeff j ∈ A) ∧ (∀ i, IsMW A f (μ i)) ∧
        y = ∑ i, (aeval f (C₁ i) + μ i) * z i)
    (s : F) (w : ι → F) (hsT : InT L f s) (hw : ∀ i, IsW A f (w i)) (hs : s = ∑ i, w i * z i) :
    ∀ (N : ℕ) (D : L[X]) (P : ι → L[X]), D ≠ 0 → D.natDegree ≤ N →
      (∀ i, w i * aeval f D = aeval f (P i)) → ∀ i, IsNormalizedFraction A f (w i) := by
  classical
  have clear (d : ℕ) : ∀ (D : L[X]) (P : ι → L[X]), D.natDegree = d → D ≠ 0 →
      (∀ i, w i * aeval f D = aeval f (P i)) → ∀ i, IsNormalizedFraction A f (w i) := by
    induction d using Nat.strong_induction_on with
    | ind d smaller =>
      intro D P hd hD0 hP
      by_cases hsmall : ∃ c ∈ D.roots, A.valuation c ≤ 1
      · obtain ⟨c, hc, hcv⟩ := hsmall
        obtain ⟨E, Q, hE0, hlt, hQ⟩ :=
          ZfSol.caseA A hf z hzT hzind hres s w hsT hs D P hD0 hP hcv ((mem_roots hD0).mp hc)
        exact smaller E.natDegree (hd ▸ hlt) E Q rfl hE0 hQ
      · intro i
        refine ZfSol.caseB A hf (hw i) hD0 (fun c hc ↦ ?_) (hP i)
        exact lt_of_not_ge fun hv ↦ hsmall ⟨c, hc, hv⟩
  intro _ D P hD0 _ hP
  exact clear D.natDegree D P rfl hD0 hP

open ZfSol in
theorem _root_.ValuationSubring.exists_eq_aeval_div_of_forall_valuationSubring_mem_of_eq_sum_mul
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    {ι : Type*} [Fintype ι] (z : ι → F)
    (hzT : ∀ i, ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → z i ∈ V)
    (hzind : LinearIndependent (IntermediateField.adjoin L ({f} : Set F)) z)
    (hres : ∀ (y : F) (w : ι → F),
      (∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → y ∈ V) →
      (∀ i, ∃ p q : L[X], (∀ j, p.coeff j ∈ A) ∧
        ((∀ j, A.valuation (q.coeff j) ≤ 1) ∧ ∃ d, A.valuation (q.coeff d) = 1) ∧
        w i * aeval f q = aeval f p) →
      y = ∑ i, w i * z i →
      ∃ (C₁ : ι → L[X]) (μ : ι → F), (∀ i j, (C₁ i).coeff j ∈ A) ∧
        (∀ i, ∃ p q : L[X], (∀ j, A.valuation (p.coeff j) < 1) ∧
          ((∀ j, A.valuation (q.coeff j) ≤ 1) ∧ ∃ d, A.valuation (q.coeff d) = 1) ∧
          μ i * aeval f q = aeval f p) ∧
        y = ∑ i, (aeval f (C₁ i) + μ i) * z i)
    (s : F) (w : ι → F)
    (hsT : ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → s ∈ V)
    (hw : ∀ i, ∃ p q : L[X], (∀ j, p.coeff j ∈ A) ∧
      ((∀ j, A.valuation (q.coeff j) ≤ 1) ∧ ∃ d, A.valuation (q.coeff d) = 1) ∧
      w i * aeval f q = aeval f p)
    (hs : s = ∑ i, w i * z i) (i : ι) :
    ∃ p t : L[X], (∀ j, p.coeff j ∈ A) ∧
      (A.valuation (t.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (t.coeff j) < 1) ∧
      w i = aeval f p / aeval f t := by
  classical
  have hind (g : ι → F) (hg : ∀ j, g j ∈ IntermediateField.adjoin L ({f} : Set F))
      (hsum : ∑ j, g j * z j = 0) (j : ι) : g j = 0 := by
    let c : ι → IntermediateField.adjoin L ({f} : Set F) := fun k ↦ ⟨g k, hg k⟩
    have h : ∑ k, c k • z k = 0 := by
      simpa only [IntermediateField.smul_def, smul_eq_mul, c] using hsum
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp hzind c h j)
  have hW (j : ι) : IsW A f (w j) := hw j
  choose p q hp hq hwP using hw
  let D := ∏ j, q j
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ IsPrim.ne_zero A (hq j)
  have hdvd (j : ι) : q j ∣ D := Finset.dvd_prod_of_mem q (Finset.mem_univ j)
  choose r hr using hdvd
  have hcommon (j : ι) : w j * aeval f D = aeval f (p j * r j) := by
    rw [hr j, map_mul, ← mul_assoc, hwP j, map_mul]
  exact ZfSol.main A hf z hzT hind hres s w hsT hW hs D.natDegree D
    (fun j ↦ p j * r j) hD le_rfl hcommon i

end ValuationSubring_exists_eq_aeval_div_of_forall_valuationSubring_mem_of_eq_sum_mul
end AlgebraicCurves.Valuations.Proofs
end ProofImplementation

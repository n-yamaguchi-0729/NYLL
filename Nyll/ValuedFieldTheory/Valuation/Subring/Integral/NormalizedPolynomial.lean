/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.MultisetLinearFactorNormalization
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr.Core
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Integral coefficients and normalized polynomials over valuation rings -/

@[expose] public section

open IsLocalRing Polynomial

namespace ValuationSubring.NormalizedPolynomial

variable {L : Type*} [Field L] (A : ValuationSubring L)

/-- The condition that all coefficients of a polynomial belong to the valuation ring. -/
def ACoeff (p : L[X]) : Prop := ∀ j, p.coeff j ∈ A

private noncomputable def liftedPolynomials : Subring L[X] :=
  (Polynomial.mapRingHom A.subtype).range

private theorem acoeff_iff_mem_range (p : L[X]) :
    ACoeff A p ↔ p ∈ liftedPolynomials A := by
  change ACoeff A p ↔ p ∈ Polynomial.lifts A.subtype
  rw [Polynomial.lifts_iff_coeff_lifts]
  refine ⟨fun hp n => ⟨⟨p.coeff n, hp n⟩, rfl⟩, fun hp n => ?_⟩
  obtain ⟨c, hc⟩ := hp n
  rw [← hc]
  exact c.property

theorem ACoeff.exists_map {p : L[X]} (hp : ACoeff A p) :
    ∃ q : A[X], q.map A.subtype = p :=
  (Polynomial.mem_lifts p).mp ((acoeff_iff_mem_range A p).mp hp)

theorem ACoeff.zero : ACoeff A (0 : L[X]) :=
  (acoeff_iff_mem_range A _).mpr (liftedPolynomials A).zero_mem

theorem ACoeff.one : ACoeff A (1 : L[X]) :=
  (acoeff_iff_mem_range A _).mpr (liftedPolynomials A).one_mem

theorem ACoeff.C {a : L} (ha : a ∈ A) : ACoeff A (C a) :=
  (acoeff_iff_mem_range A _).mpr
    (Polynomial.C'_mem_lifts (f := A.subtype) ⟨⟨a, ha⟩, rfl⟩)

theorem ACoeff.X : ACoeff A (X : L[X]) :=
  (acoeff_iff_mem_range A _).mpr (Polynomial.X_mem_lifts A.subtype)

theorem ACoeff.add {p q : L[X]} (hp : ACoeff A p) (hq : ACoeff A q) : ACoeff A (p + q) :=
  (acoeff_iff_mem_range A _).mpr ((liftedPolynomials A).add_mem
    ((acoeff_iff_mem_range A p).mp hp) ((acoeff_iff_mem_range A q).mp hq))

theorem ACoeff.neg {p : L[X]} (hp : ACoeff A p) : ACoeff A (-p) :=
  (acoeff_iff_mem_range A _).mpr ((liftedPolynomials A).neg_mem ((acoeff_iff_mem_range A p).mp hp))

theorem ACoeff.sub {p q : L[X]} (hp : ACoeff A p) (hq : ACoeff A q) : ACoeff A (p - q) :=
  (acoeff_iff_mem_range A _).mpr ((liftedPolynomials A).sub_mem
    ((acoeff_iff_mem_range A p).mp hp) ((acoeff_iff_mem_range A q).mp hq))

theorem ACoeff.mul {p q : L[X]} (hp : ACoeff A p) (hq : ACoeff A q) : ACoeff A (p * q) :=
  (acoeff_iff_mem_range A _).mpr ((liftedPolynomials A).mul_mem
    ((acoeff_iff_mem_range A p).mp hp) ((acoeff_iff_mem_range A q).mp hq))

theorem ACoeff.multiset_prod {ι : Type*} (s : Multiset ι) (g : ι → L[X])
    (hg : ∀ i ∈ s, ACoeff A (g i)) : ACoeff A (s.map g).prod := by
  apply (acoeff_iff_mem_range A _).mpr
  apply multiset_prod_mem
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hp
  exact (acoeff_iff_mem_range A _).mp (hg i hi)

theorem ACoeff.divX {p : L[X]} (hp : ACoeff A p) : ACoeff A (divX p) :=
  fun j => by rw [coeff_divX]; exact hp _

theorem ACoeff.valuation_le {p : L[X]} (hp : ACoeff A p) (j : ℕ) :
    A.valuation (p.coeff j) ≤ 1 :=
  A.valuation_le_one ⟨p.coeff j, hp j⟩

theorem acoeff_of_valuation_le {p : L[X]} (hp : ∀ j, A.valuation (p.coeff j) ≤ 1) :
    ACoeff A p := fun j ↦ A.mem_of_valuation_le_one (p.coeff j) (hp j)

theorem ACoeff.X_pow (n : ℕ) : ACoeff A ((Polynomial.X : L[X]) ^ n) :=
  (acoeff_iff_mem_range A _).mpr (Polynomial.X_pow_mem_lifts A.subtype n)

theorem ACoeff.prod {ι : Type*} (s : Finset ι) (g : ι → L[X])
    (hg : ∀ i ∈ s, ACoeff A (g i)) : ACoeff A (∏ i ∈ s, g i) :=
  (acoeff_iff_mem_range A _).mpr (prod_mem fun i hi => (acoeff_iff_mem_range A _).mp (hg i hi))

/-- A polynomial with unit-valued constant coefficient and strictly smaller other coefficients. -/
def IsGood (t : L[X]) : Prop :=
  A.valuation (t.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (t.coeff j) < 1

theorem IsGood.valuation_le {t : L[X]} (ht : IsGood A t) (j : ℕ) :
    A.valuation (t.coeff j) ≤ 1 := by
  by_cases hj : j = 0
  · rw [hj, ht.1]
  · exact (ht.2 j hj).le

theorem IsGood.acoeff {t : L[X]} (ht : IsGood A t) : ACoeff A t :=
  acoeff_of_valuation_le A (ht.valuation_le A)

theorem IsGood.coeff_zero_ne {t : L[X]} (ht : IsGood A t) : t.coeff 0 ≠ 0 := by
  intro h
  have hval := ht.1
  rw [h, map_zero] at hval
  exact zero_ne_one hval

theorem IsGood.ne_zero {t : L[X]} (ht : IsGood A t) : t ≠ 0 := fun h =>
  ht.coeff_zero_ne A (by rw [h, coeff_zero])

/-- Reduction is a nonzero monomial exactly when its indicated coefficient is a unit
and every other coefficient belongs to the maximal ideal. -/
theorem map_residue_eq_monomial_iff (p : A[X]) (d : ℕ) :
    (A.valuation ((p.map A.subtype).coeff d) = 1 ∧
      ∀ n, n ≠ d → A.valuation ((p.map A.subtype).coeff n) < 1) ↔
      ∃ r : ResidueField A, r ≠ 0 ∧ p.map (residue A) = monomial d r := by
  constructor
  · intro hp
    have hu : IsUnit (p.coeff d) := (A.valuation_eq_one_iff _).mpr (by
      simpa only [coeff_map, ValuationSubring.subtype_apply] using hp.1)
    refine ⟨residue A (p.coeff d), (residue_ne_zero_iff_isUnit _).mpr hu, ?_⟩
    ext n
    by_cases hn : n = d
    · subst n
      rw [coeff_map, coeff_monomial_same]
    · rw [coeff_map, coeff_monomial_of_ne _ hn]
      apply (residue_eq_zero_iff _).mpr
      apply (A.valuation_lt_one_iff _).mpr
      simpa only [coeff_map, ValuationSubring.subtype_apply] using hp.2 n hn
  · rintro ⟨r, hr, hred⟩
    have hcoeff (n : ℕ) := congrArg (fun q : (ResidueField A)[X] => q.coeff n) hred
    refine ⟨?_, fun n hn => ?_⟩
    · rw [coeff_map, ValuationSubring.subtype_apply]
      apply (A.valuation_eq_one_iff _).mp
      apply (residue_ne_zero_iff_isUnit _).mp
      have hzero : residue A (p.coeff d) = r := by
        simpa only [coeff_map, coeff_monomial_same] using hcoeff d
      simpa only [hzero] using hr
    · rw [coeff_map, ValuationSubring.subtype_apply]
      apply (A.valuation_lt_one_iff _).mp
      apply (residue_eq_zero_iff _).mp
      simpa only [coeff_map, coeff_monomial_of_ne _ hn] using hcoeff n

private theorem isGood_map_iff (p : A[X]) :
    IsGood A (p.map A.subtype) ↔
      ∃ r : ResidueField A, r ≠ 0 ∧ p.map (residue A) = C r := by
  simpa only [IsGood, monomial_zero_left] using map_residue_eq_monomial_iff A p 0

theorem IsGood.one : IsGood A (1 : L[X]) := by
  rw [← Polynomial.map_one (f := A.subtype)]
  exact (isGood_map_iff A 1).mpr ⟨1, one_ne_zero, by rw [Polynomial.map_one, C_1]⟩

theorem IsGood.one_sub {c : L} (hc : A.valuation c < 1) :
    IsGood A (1 - Polynomial.C c * Polynomial.X : L[X]) := by
  let b : A := ⟨c, (A.valuation_le_one_iff _).mp hc.le⟩
  have hb : residue A b = 0 :=
    (residue_eq_zero_iff _).mpr ((A.valuation_lt_one_iff b).mpr hc)
  have h : IsGood A ((1 - C b * X : A[X]).map A.subtype) := by
    refine (isGood_map_iff A _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_C, map_X,
      hb, C_0, zero_mul, sub_zero, C_1]
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_C, map_X,
    ValuationSubring.subtype_apply, b] using h

theorem IsGood.mul {t s : L[X]} (ht : IsGood A t) (hs : IsGood A s) : IsGood A (t * s) := by
  obtain ⟨p, rfl⟩ := ACoeff.exists_map A (ht.acoeff A)
  obtain ⟨q, rfl⟩ := ACoeff.exists_map A (hs.acoeff A)
  obtain ⟨r, hr, hp⟩ := (isGood_map_iff A p).mp ht
  obtain ⟨u, hu, hq⟩ := (isGood_map_iff A q).mp hs
  rw [← Polynomial.map_mul]
  refine (isGood_map_iff A _).mpr ⟨r * u, mul_ne_zero hr hu, ?_⟩
  rw [Polynomial.map_mul, hp, hq, C_mul]

theorem IsGood.multiset_prod_one_sub (rs : Multiset L) (hrs : ∀ r ∈ rs, A.valuation r < 1) :
    IsGood A (rs.map fun r => (1 - Polynomial.C r * Polynomial.X : L[X])).prod := by
  let G : Submonoid L[X] := { carrier := {q | IsGood A q}
                              one_mem' := IsGood.one A
                              mul_mem' := fun hp hq ↦ IsGood.mul A hp hq }
  change _ ∈ G
  apply multiset_prod_mem
  rintro q hq
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
  exact IsGood.one_sub A (hrs r hr)

theorem coeff_zero_multiset_prod_one_sub (rs : Multiset L) :
    ((rs.map fun r => (1 - Polynomial.C r * Polynomial.X : L[X])).prod).coeff 0 = 1 := by
  have hconst (r : L) : constantCoeff (1 - C r * X : L[X]) = 1 := by
    change (1 - C r * X : L[X]).coeff 0 = 1
    simp only [coeff_sub, AddMonoidAlgebra.coeff_one_zero, coeff_mul_X_zero, sub_zero]
  change constantCoeff _ = 1
  rw [map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_apply, hconst, Multiset.prod_map_one]

private theorem IsGood.valuation_eval_eq_one_of_mem {t : L[X]} (ht : IsGood A t) {c : L}
    (hc : c ∈ A) : A.valuation (t.eval c) = 1 := by
  obtain ⟨p, rfl⟩ := ACoeff.exists_map A (ht.acoeff A)
  obtain ⟨r, hr, hred⟩ := (isGood_map_iff A p).mp ht
  let a : A := ⟨c, hc⟩
  have hcoe : ((p.eval a : A) : L) = (p.map A.subtype).eval c := by
    change A.subtype (p.eval a) = (p.map A.subtype).eval (A.subtype a)
    rw [eval_map, eval₂_at_apply]
  rw [← hcoe]
  apply (A.valuation_eq_one_iff _).mp
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [← eval₂_at_apply, ← eval_map, hred, eval_C]
  exact hr

theorem IsGood.valuation_eval_eq_one {t : L[X]} (ht : IsGood A t) {c : L}
    (hc : A.valuation c < 1) : A.valuation (t.eval c) = 1 :=
  ht.valuation_eval_eq_one_of_mem A ((A.valuation_le_one_iff _).mp hc.le)

theorem IsGood.one_lt_valuation_of_isRoot {t : L[X]} (ht : IsGood A t) {ρ : L}
    (hρ : t.IsRoot ρ) : 1 < A.valuation ρ := by
  apply lt_of_not_ge
  intro hle
  have hval := ht.valuation_eval_eq_one_of_mem A ((A.valuation_le_one_iff _).mp hle)
  rw [show t.eval ρ = 0 from hρ, map_zero] at hval
  exact zero_ne_one hval

theorem IsGood.coeff_mem {t : L[X]} (ht : IsGood A t) (j : ℕ) : t.coeff j ∈ A :=
  ht.acoeff A j

/-- A split polynomial whose roots lie outside the valuation ring factors into a scalar
and linear polynomials with constant coefficient one. -/
theorem exists_eq_C_mul_prod_one_sub_of_splits {p : L[X]} (h : p.Splits) :
    p.coeff 0 ≠ 0 → (∀ x, p.IsRoot x → 1 < A.valuation x) →
      ∃ rs : Multiset L, (∀ r ∈ rs, A.valuation r < 1) ∧
        p = C (p.coeff 0) * (rs.map fun r => (1 - C r * X : L[X])).prod := by
  induction h using Submonoid.closure_induction with
  | mem f hf =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hf
    · intro _ _
      refine ⟨0, fun r hr ↦ (Multiset.notMem_zero r hr).elim, ?_⟩
      rw [Multiset.map_zero, Multiset.prod_zero, mul_one, coeff_C_zero]
    · intro ha hroot
      have ha0 : a ≠ 0 := by
        simpa only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] using ha
      have hroot' : (X + C a : L[X]).IsRoot (-a) := by
        change (X + C a : L[X]).eval (-a) = 0
        rw [eval_add, eval_X, eval_C, neg_add_cancel]
      refine ⟨{(-a)⁻¹}, ?_, ?_⟩
      · intro r hr
        rw [Multiset.mem_singleton.mp hr, map_inv₀]
        exact inv_lt_one_of_one_lt₀ (hroot (-a) hroot')
      · have hmul : a * (-a)⁻¹ = -1 := by
          rw [inv_neg, mul_neg, mul_inv_cancel₀ ha0]
        rw [Multiset.map_singleton, Multiset.prod_singleton, coeff_add, coeff_X_zero,
          coeff_C_zero, zero_add, mul_sub, mul_one, ← mul_assoc, ← C_mul, hmul, C_neg, C_1,
          neg_one_mul, sub_neg_eq_add, add_comm]
  | one =>
    intro _ _
    refine ⟨0, fun r hr ↦ (Multiset.notMem_zero r hr).elim, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, mul_one, AddMonoidAlgebra.coeff_one_zero, C_1]
  | mul f g _ _ ihF ihG =>
    intro hfg hroot
    change constantCoeff (f * g) ≠ 0 at hfg
    rw [map_mul, constantCoeff_apply, constantCoeff_apply] at hfg
    obtain ⟨u, hu, hf⟩ := ihF (left_ne_zero_of_mul hfg) fun x hx ↦
      hroot x (by change (f * g).eval x = 0; rw [eval_mul, show f.eval x = 0 from hx, zero_mul])
    obtain ⟨v, hv, hg⟩ := ihG (right_ne_zero_of_mul hfg) fun x hx ↦
      hroot x (by change (f * g).eval x = 0; rw [eval_mul, show g.eval x = 0 from hx, mul_zero])
    refine ⟨u + v, fun x hx ↦ (Multiset.mem_add.mp hx).elim (hu x) (hv x), ?_⟩
    change f * g = C (constantCoeff (f * g)) * _
    rw [map_mul, constantCoeff_apply, constantCoeff_apply, Multiset.map_add, Multiset.prod_add]
    calc
      f * g = (C (f.coeff 0) * (u.map fun r => 1 - C r * X).prod) *
          (C (g.coeff 0) * (v.map fun r => 1 - C r * X).prod) :=
        congrArg₂ (· * ·) hf hg
      _ = _ := by rw [C_mul]; ac_rfl

theorem IsGood.exists_eq_C_mul_prod [IsAlgClosed L] {s : L[X]} (hs : IsGood A s) :
    ∃ rs : Multiset L, (∀ r ∈ rs, A.valuation r < 1) ∧
      s = C (s.coeff 0) * (rs.map fun r => (1 - C r * X : L[X])).prod := by
  exact exists_eq_C_mul_prod_one_sub_of_splits A (IsAlgClosed.splits s) (hs.coeff_zero_ne A)
    (fun _ ↦ hs.one_lt_valuation_of_isRoot A)

theorem aeval_ne_zero_of_isGood {F : Type*} [Field F] [Algebra L F] {g : F}
    (hg : Transcendental L g) {t : L[X]} (ht : IsGood A t) : aeval g t ≠ 0 := fun h =>
  ht.ne_zero A ((map_eq_zero_iff _ (transcendental_iff_injective.mp hg)).mp h)

variable {F : Type*} [Field F] [Algebra L F]

/-- The condition of admitting a polynomial fraction with a good denominator at the given
element. -/
def IsLam (g x : F) : Prop :=
  let evaluation : L[X] →ₐ[L] F := aeval g
  ∃ numerator denominator : L[X], ACoeff A numerator ∧ IsGood A denominator ∧
    x * evaluation denominator = evaluation numerator

private noncomputable def evaluatedPolynomials (g : F) : Subring F :=
  (liftedPolynomials A).map (aeval g : L[X] →ₐ[L] F).toRingHom

private theorem eval_mem_evaluatedPolynomials (g : F) {p : L[X]} (hp : ACoeff A p) :
    aeval g p ∈ evaluatedPolynomials A g :=
  ⟨p, (acoeff_iff_mem_range A p).mp hp, rfl⟩

private theorem isLam_iff_mul_mem {g x : F} :
    IsLam A g x ↔ ∃ t : L[X], IsGood A t ∧ x * aeval g t ∈ evaluatedPolynomials A g := by
  constructor
  · rintro ⟨p, t, hp, ht, h⟩
    exact ⟨t, ht, h.symm ▸ eval_mem_evaluatedPolynomials A g hp⟩
  · rintro ⟨t, ht, p, hp, h⟩
    exact ⟨p, t, (acoeff_iff_mem_range A p).mpr hp, ht, h.symm⟩


theorem isLam_aeval (g : F) {p : L[X]} (hp : ACoeff A p) : IsLam A g (aeval g p) := by
  refine (isLam_iff_mul_mem A).mpr ⟨1, IsGood.one A, ?_⟩
  rw [map_one, mul_one]
  exact eval_mem_evaluatedPolynomials A g hp

theorem isLam_algebraMap (g : F) {a : L} (ha : a ∈ A) : IsLam A g (algebraMap L F a) := by
  simpa only [aeval_C] using isLam_aeval A g (ACoeff.C A ha)

theorem isLam_zero (g : F) : IsLam A g 0 := by
  refine (isLam_iff_mul_mem A).mpr ⟨1, IsGood.one A, ?_⟩
  rw [zero_mul]
  exact (evaluatedPolynomials A g).zero_mem

theorem isLam_one (g : F) : IsLam A g 1 := by
  refine (isLam_iff_mul_mem A).mpr ⟨1, IsGood.one A, ?_⟩
  rw [map_one, mul_one]
  exact (evaluatedPolynomials A g).one_mem

theorem IsLam.add {g x y : F} (hx : IsLam A g x) (hy : IsLam A g y) : IsLam A g (x + y) := by
  obtain ⟨t, ht, hx⟩ := (isLam_iff_mul_mem A).mp hx
  obtain ⟨s, hs, hy⟩ := (isLam_iff_mul_mem A).mp hy
  refine (isLam_iff_mul_mem A).mpr ⟨t * s, IsGood.mul A ht hs, ?_⟩
  rw [map_mul, add_mul, ← mul_assoc, mul_comm (aeval g t) (aeval g s), ← mul_assoc]
  let R := evaluatedPolynomials A g
  exact R.add_mem (R.mul_mem hx (eval_mem_evaluatedPolynomials A g (hs.acoeff A)))
    (R.mul_mem hy (eval_mem_evaluatedPolynomials A g (ht.acoeff A)))

theorem IsLam.mul {g x y : F} (hx : IsLam A g x) (hy : IsLam A g y) : IsLam A g (x * y) := by
  obtain ⟨t, ht, hx⟩ := (isLam_iff_mul_mem A).mp hx
  obtain ⟨s, hs, hy⟩ := (isLam_iff_mul_mem A).mp hy
  refine (isLam_iff_mul_mem A).mpr ⟨t * s, IsGood.mul A ht hs, ?_⟩
  rw [map_mul, show (x * y) * (aeval g t * aeval g s) =
    (x * aeval g t) * (y * aeval g s) by ac_rfl]
  exact (evaluatedPolynomials A g).mul_mem hx hy

theorem IsLam.mul_self {g x : F} (hx : IsLam A g x) : IsLam A g (g * x) := by
  simpa only [aeval_X] using IsLam.mul A (isLam_aeval A g (ACoeff.X A)) hx

theorem IsLam.exists_eq_add_mul {g x : F} (hg : Transcendental L g) (hx : IsLam A g x) :
    ∃ a ∈ A, ∃ x', IsLam A g x' ∧ x = algebraMap L F a + g * x' := by
  obtain ⟨p, t, hp, ht, hxt⟩ := hx
  obtain ⟨P, rfl⟩ := ACoeff.exists_map A hp
  obtain ⟨T, rfl⟩ := ACoeff.exists_map A (ht.acoeff A)
  have hunit : IsUnit (T.coeff 0) := (A.valuation_eq_one_iff _).mpr (by
    simpa only [coeff_map, ValuationSubring.subtype_apply] using ht.1)
  let u : Aˣ := hunit.unit
  let a : A := P.coeff 0 * u⁻¹
  have ha : a * T.coeff 0 = P.coeff 0 := by
    change (P.coeff 0 * ↑u⁻¹) * T.coeff 0 = _
    rw [← hunit.unit_spec, mul_assoc, Units.inv_mul, mul_one]
  have hconst : (P - C a * T).coeff 0 = 0 := by
    rw [coeff_sub, coeff_C_mul, ha, sub_self]
  obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hconst
  have hpoly : P = C a * T + X * Q := by
    rw [← hQ, add_sub_cancel]
  have hq : ACoeff A (Q.map A.subtype) :=
    (acoeff_iff_mem_range A _).2 ⟨Q, rfl⟩
  have ht0 := aeval_ne_zero_of_isGood A hg ht
  let z := aeval g (Q.map A.subtype) / aeval g (T.map A.subtype)
  have hz : z * aeval g (T.map A.subtype) = aeval g (Q.map A.subtype) :=
    div_mul_cancel₀ _ ht0
  refine ⟨a, a.property, z, ⟨Q.map A.subtype, T.map A.subtype, hq, ht, hz⟩, ?_⟩
  have hEval := congrArg (fun R : A[X] ↦ aeval g (R.map A.subtype)) hpoly
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_add, map_mul,
    aeval_C, aeval_X] at hEval
  apply mul_right_cancel₀ ht0
  rw [hxt, hEval, add_mul, mul_assoc, hz, ValuationSubring.subtype_apply]

theorem IsLam.exists_mul_one_sub_eq {g x : F} (hg : Transcendental L g) (hx : IsLam A g x)
    {c : L} (hc : A.valuation c < 1) :
    ∃ x', IsLam A g x' ∧ x' * (1 - algebraMap L F c * g) = x := by
  obtain ⟨p, t, hp, ht, hxt⟩ := hx
  let s : L[X] := 1 - C c * X
  have hs : IsGood A s := IsGood.one_sub A hc
  have hEval : aeval g s = 1 - algebraMap L F c * g := by
    simp only [s, map_sub, map_one, map_mul, aeval_C, aeval_X]
  let y := x / aeval g s
  have hy : y * aeval g s = x :=
    div_mul_cancel₀ _ (aeval_ne_zero_of_isGood A hg hs)
  refine ⟨y, ⟨p, s * t, hp, IsGood.mul A hs ht, ?_⟩, hEval ▸ hy⟩
  rw [map_mul, ← mul_assoc, hy, hxt]

end ValuationSubring.NormalizedPolynomial

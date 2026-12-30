/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Taylor expansion at a place

Iterate the shift that removes the constant term. When the parameter has
order one, this is a linear endomorphism of the local ring. The coefficients
of the product are obtained by working with the shifted power series.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

/-- Remove the constant coefficient and divide by the parameter. -/
def taylorShift (v : Place K F) (t x : F) : F :=
  (x - algebraMap K F (v.evalAt x)) * t⁻¹

/-- Iterate the shift to obtain the remaining series. -/
def taylorRem (v : Place K F) (t f : F) : ℕ → F :=
  fun n => (v.taylorShift t)^[n] f

/-- Evaluate the remainder after the given number of shifts. -/
def taylorCoeff (v : Place K F) (t : F) (r : ℕ) (f : F) : K :=
  (v.evalAt ∘ (v.taylorShift t)^[r]) f

variable (v : Place K F) (t f : F)

@[simp]
theorem taylorRem_zero : taylorRem v t f 0 = f := rfl

theorem taylorRem_succ (r : ℕ) :
    taylorRem v t f (r + 1)
      = (taylorRem v t f r - algebraMap K F (v.evalAt (taylorRem v t f r))) * t⁻¹ :=
  Function.iterate_succ_apply' (v.taylorShift t) r f
@[simp]
theorem taylorCoeff_zero : taylorCoeff v t 0 f = v.evalAt f := rfl

theorem taylorCoeff_eq (r : ℕ) : taylorCoeff v t r f = v.evalAt (taylorRem v t f r) := rfl

theorem taylorRem_succ' (r : ℕ) :
    taylorRem v t f (r + 1)
      = (taylorRem v t f r - algebraMap K F (taylorCoeff v t r f)) * t⁻¹ :=
  v.taylorRem_succ t f r

theorem taylorRem_succ_eq_taylorRem_taylorRem_one
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t f : F) (r : ℕ) :
    taylorRem v t f (r + 1) = taylorRem v t (taylorRem v t f 1) r := by
  exact Function.iterate_succ_apply (v.taylorShift t) r f

theorem taylorCoeff_succ_eq_taylorCoeff_taylorRem_one
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t f : F) (r : ℕ) :
    taylorCoeff v t (r + 1) f = taylorCoeff v t r (taylorRem v t f 1) := by
  exact congrArg v.evalAt (v.taylorRem_succ_eq_taylorRem_taylorRem_one t f r)

theorem taylorRem_algebraMap_one (v : Place K F) (t : F) (c : K) :
    taylorRem v t (algebraMap K F c) 1 = 0 := by
  change (algebraMap K F c - algebraMap K F (v.evalAt (algebraMap K F c))) * t⁻¹ = 0
  rw [v.evalAt_algebraMap, sub_self, zero_mul]

theorem taylorRem_zero_fun (v : Place K F) (t : F) (r : ℕ) : taylorRem v t 0 r = 0 := by
  have fixed : v.taylorShift t 0 = 0 := by
    simpa only [map_zero] using! v.taylorRem_algebraMap_one t 0
  exact Function.iterate_fixed fixed r

theorem taylorCoeff_zero_fun (v : Place K F) (t : F) (r : ℕ) : taylorCoeff v t r 0 = 0 := by
  rw [taylorCoeff_eq, taylorRem_zero_fun]
  simpa only [map_zero] using v.evalAt_algebraMap 0

theorem taylorCoeff_algebraMap
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t : F) (c : K) (n : ℕ) :
    taylorCoeff v t n (algebraMap K F c) = if n = 0 then c else 0 := by
  cases n with
  | zero => exact v.evalAt_algebraMap c
  | succ n =>
    simpa only [taylorCoeff_succ_eq_taylorCoeff_taylorRem_one, taylorRem_algebraMap_one,
      Nat.succ_ne_zero, ite_false] using (taylorCoeff_zero_fun v t n :
        taylorCoeff v t n 0 = 0)

theorem taylorRem_eq_add_mul_succ {t : F} (ht : t ≠ 0) (f : F) (r : ℕ) :
    taylorRem v t f r
      = algebraMap K F (taylorCoeff v t r f) + t * taylorRem v t f (r + 1) := by
  rw [taylorRem_succ', mul_left_comm, mul_inv_cancel₀ ht, mul_one]
  abel

theorem eq_sum_taylorCoeff_mul_pow_add_pow_mul_taylorRem {t : F} (ht : t ≠ 0) (f : F) (n : ℕ) :
    f = (∑ q ∈ Finset.range n, algebraMap K F (taylorCoeff v t q f) * t ^ q)
        + t ^ n * taylorRem v t f n := by
  let tail (i : ℕ) := t ^ i * v.taylorRem t f i
  have diff (i : ℕ) : algebraMap K F (v.taylorCoeff t i f) * t ^ i =
      tail i - tail (i + 1) := by
    dsimp only [tail]
    rw [pow_succ, mul_assoc, ← mul_sub, mul_comm (algebraMap K F _)]
    exact congrArg (t ^ i * ·) (eq_sub_of_add_eq (v.taylorRem_eq_add_mul_succ ht f i).symm)
  change f = _ + tail n
  simp only [diff]
  rw [Finset.sum_range_sub' tail n, sub_add_cancel]
  exact (show tail 0 = f by rw [show tail 0 = t ^ 0 * f from rfl, pow_zero, one_mul]).symm

private theorem parameter_ne_zero (v : Place K F) {t : F} (ht : v.ord t = 1) : t ≠ 0 :=
  fun zero => zero_ne_one ((v.ord_zero.symm.trans (congrArg v.ord zero.symm)).trans ht)

end Place

end AlgebraicCurve

open AlgebraicCurve AlgebraicCurve.Place

namespace AlgebraicCurves.Places.Proofs

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place_taylorRem_mem_toValuationSubring.ProofAuxJetT1

theorem sub_evalAt_mul_inv_mem' (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {g : F} (hg : g ∈ v.toValuationSubring) :
    (g - algebraMap K F (v.evalAt g)) * t⁻¹ ∈ v.toValuationSubring := by
  have h := v.sub_evalAt_mem_maximalIdeal hv hg
  have disj := (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos
    (sub_mem hg (v.algebraMap_mem' (v.evalAt g)))).mp h
  rcases disj with zero | positive
  · rw [zero, zero_mul]
    exact zero_mem _
  have nz : g - algebraMap K F (v.evalAt g) ≠ 0 :=
    fun eq => positive.ne' ((congrArg v.ord eq).trans v.ord_zero)
  apply v.mem_toValuationSubring_of_ord_nonneg
  rw [v.ord_mul nz (inv_ne_zero (v.parameter_ne_zero ht)), v.ord_inv, ht]
  omega

end Place_taylorRem_mem_toValuationSubring.ProofAuxJetT1

namespace Place_forall_lt_taylorCoeff_eq_zero_iff_le_ord.ProofAuxJetT2

theorem ord_mul_inv_pow (v : Place K F) {t f : F} (ht0 : t ≠ 0) (hf0 : f ≠ 0) (ht : v.ord t = 1)
    (q : ℕ) : v.ord (f * t⁻¹ ^ q) = v.ord f - q := by
  rw [v.ord_mul hf0 (pow_ne_zero _ (inv_ne_zero ht0)), inv_pow, v.ord_inv,
    ← zpow_natCast, v.ord_zpow, ht, mul_one, sub_eq_add_neg]

end Place_forall_lt_taylorCoeff_eq_zero_iff_le_ord.ProofAuxJetT2

namespace Place_taylorCoeff_mul.ProofAuxJetT6

theorem taylorRem_one (v : Place K F) (t f : F) :
    taylorRem v t f 1 = (f - algebraMap K F (v.evalAt f)) * t⁻¹ := rfl

end Place_taylorCoeff_mul.ProofAuxJetT6

end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place

open AlgebraicCurves.Places.Proofs
open Place_taylorRem_mem_toValuationSubring.ProofAuxJetT1
open Place_forall_lt_taylorCoeff_eq_zero_iff_le_ord.ProofAuxJetT2

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem coe_smul_regular (v : Place K F) (c : K) (x : v.toValuationSubring) :
    ((c • x : v.toValuationSubring) : F) = c • (x : F) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact congrArg (· * (x : F)) (v.coe_algebraMap c)

/-- The shift restricted to regular functions. -/
def regularShift (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) :
    Module.End K v.toValuationSubring where
  toFun a := ⟨v.taylorShift t a, sub_evalAt_mul_inv_mem' v hv ht a.property⟩
  map_add' x y := by
    apply Subtype.ext
    change v.taylorShift t ((x : F) + y) = v.taylorShift t x + v.taylorShift t y
    unfold taylorShift
    rw [v.evalAt_add_of_mem hv x.property y.property, map_add, ← add_mul]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [RingHom.id_apply]
    change v.taylorShift t ((c • x : v.toValuationSubring) : F) =
      ((c • (⟨_, _⟩ : v.toValuationSubring) : v.toValuationSubring) : F)
    rw [coe_smul_regular, coe_smul_regular]
    change v.taylorShift t (c • (x : F)) = c • v.taylorShift t x
    unfold taylorShift
    rw [v.evalAt_smul_of_mem hv c x.property, map_mul, Algebra.smul_def, Algebra.smul_def,
      ← mul_sub, mul_assoc]

theorem regularShift_pow (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    (x : v.toValuationSubring) (n : ℕ) :
    (((v.regularShift hv ht) ^ n) x : F) = v.taylorRem t x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', taylorRem_succ]
    exact congrArg (v.taylorShift t) ih

theorem taylorRem_mem_toValuationSubring
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f : F}
    (hf : f ∈ v.toValuationSubring) (r : ℕ) :
    taylorRem v t f r ∈ v.toValuationSubring := by
  exact (v.regularShift_pow hv ht ⟨f, hf⟩ r) ▸
    (((v.regularShift hv ht) ^ r) ⟨f, hf⟩).property

theorem taylorRem_add
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) (r : ℕ) :
    taylorRem v t (f + g) r = taylorRem v t f r + taylorRem v t g r := by
  let S := (v.regularShift hv ht) ^ r
  have linear := congrArg (fun x : v.toValuationSubring => (x : F))
    (map_add S ⟨f, hf⟩ ⟨g, hg⟩)
  simpa only [S, AddMemClass.coe_add, v.regularShift_pow hv ht] using linear

theorem taylorRem_smul
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f : F}
    (hf : f ∈ v.toValuationSubring) (c : K) (r : ℕ) :
    taylorRem v t (c • f) r = c • taylorRem v t f r := by
  let x : v.toValuationSubring := ⟨f, hf⟩
  have commutes := ((v.regularShift hv ht) ^ r).map_smul c x
  calc
    _ = ((((v.regularShift hv ht) ^ r) (c • x)) : F) :=
      by rw [v.regularShift_pow, coe_smul_regular]
    _ = _ := by
      rw [commutes, coe_smul_regular]
      exact congrArg (c • ·) (v.regularShift_pow hv ht x r)

theorem taylorCoeff_add
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) (r : ℕ) :
    taylorCoeff v t r (f + g) = taylorCoeff v t r f + taylorCoeff v t r g := by
  exact (congrArg v.evalAt (v.taylorRem_add hv ht hf hg r)).trans
    (v.evalAt_add_of_mem hv (v.taylorRem_mem_toValuationSubring hv ht hf r)
      (v.taylorRem_mem_toValuationSubring hv ht hg r))

theorem taylorCoeff_smul
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f : F}
    (hf : f ∈ v.toValuationSubring) (c : K) (r : ℕ) :
    taylorCoeff v t r (c • f) = c * taylorCoeff v t r f := by
  exact (congrArg v.evalAt (v.taylorRem_smul hv ht hf c r)).trans
    (v.evalAt_smul_of_mem hv c (v.taylorRem_mem_toValuationSubring hv ht hf r))

theorem taylorRem_eq_mul_inv_pow_of_forall_taylorCoeff_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t f : F) {e : ℕ} (h : ∀ q, q < e → taylorCoeff v t q f = 0) :
    taylorRem v t f e = f * t⁻¹ ^ e := by
  have formula (i : ℕ) (hi : i ≤ e) : taylorRem v t f i = f * t⁻¹ ^ i := by
    induction i with
    | zero => exact (mul_one f).symm.trans (congrArg (f * ·) (pow_zero t⁻¹).symm)
    | succ i ih =>
      have lower := Nat.lt_of_succ_le hi
      simp only [taylorRem_succ', h i lower, map_zero, sub_zero, ih lower.le,
        pow_succ, mul_assoc]
  exact formula e le_rfl

theorem taylorCoeff_eq_evalAt_mul_inv_pow_of_forall_taylorCoeff_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (t f : F) {e : ℕ} (h : ∀ q, q < e → taylorCoeff v t q f = 0) :
    taylorCoeff v t e f = v.evalAt (f * t⁻¹ ^ e) := by
  exact congrArg v.evalAt (v.taylorRem_eq_mul_inv_pow_of_forall_taylorCoeff_eq_zero t f h)

theorem forall_lt_taylorCoeff_eq_zero_iff_le_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f : F}
    (hf : f ∈ v.toValuationSubring) (hf0 : f ≠ 0) (e : ℕ) :
    (∀ q, q < e → taylorCoeff v t q f = 0) ↔ (e : ℤ) ≤ v.ord f := by
  have nz := v.parameter_ne_zero ht
  constructor
  · intro vanish
    have reg := v.taylorRem_mem_toValuationSubring hv ht hf e
    rw [v.taylorRem_eq_mul_inv_pow_of_forall_taylorCoeff_eq_zero t f vanish] at reg
    have bound := v.ord_nonneg_of_mem reg
    rwa [ord_mul_inv_pow v nz hf0 ht, sub_nonneg] at bound
  · intro bound q hq
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      rw [v.taylorCoeff_eq_evalAt_mul_inv_pow_of_forall_taylorCoeff_eq_zero t f
        (fun i hi => ih i hi (hi.trans hq))]
      apply v.evalAt_eq_zero_of_ord_pos (mul_ne_zero hf0 (pow_ne_zero _ (inv_ne_zero nz)))
      rw [ord_mul_inv_pow v nz hf0 ht]
      omega

theorem taylorCoeff_ord_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f : F}
    (hf : f ∈ v.toValuationSubring) (hf0 : f ≠ 0) :
    taylorCoeff v t (v.ord f).toNat f ≠ 0 := by
  have nz := v.parameter_ne_zero ht
  have order := Int.toNat_of_nonneg (v.ord_nonneg_of_mem hf)
  have vanish := (v.forall_lt_taylorCoeff_eq_zero_iff_le_ord hv ht hf hf0
    (v.ord f).toNat).mpr order.le
  rw [v.taylorCoeff_eq_evalAt_mul_inv_pow_of_forall_taylorCoeff_eq_zero t f vanish]
  apply v.evalAt_ne_zero hv (mul_ne_zero hf0 (pow_ne_zero _ (inv_ne_zero nz)))
  rw [ord_mul_inv_pow v nz hf0 ht, order, sub_self]

open PowerSeries

/-- The formal series of Taylor coefficients. -/
def taylorSeries (v : Place K F) (t f : F) : PowerSeries K :=
  PowerSeries.mk fun n => v.taylorCoeff t n f

theorem coeff_taylorSeries (v : Place K F) (t f : F) (n : ℕ) :
    coeff n (v.taylorSeries t f) = v.taylorCoeff t n f :=
  coeff_mk _ _

theorem taylorSeries_shift (v : Place K F) (t f : F) :
    v.taylorSeries t f = C (v.evalAt f) + X * v.taylorSeries t (v.taylorRem t f 1) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_taylorSeries, taylorCoeff_zero, coeff_zero_eq_constantCoeff_apply, map_add,
      map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero]
  | succ n =>
    rw [coeff_taylorSeries, taylorCoeff_succ_eq_taylorCoeff_taylorRem_one, map_add, coeff_C,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul, coeff_taylorSeries]

/-- The coefficient recurrence for a product only requires shifting its first factor. -/
theorem taylorSeries_mul (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {f g : F} (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.taylorSeries t (f * g) = v.taylorSeries t f * v.taylorSeries t g := by
  ext n
  induction n generalizing f with
  | zero =>
    rw [coeff_taylorSeries, taylorCoeff_zero, coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_taylorSeries, coeff_taylorSeries, taylorCoeff_zero, taylorCoeff_zero]
    exact v.evalAt_mul hv hf hg
  | succ n ih =>
    have sf := v.taylorRem_mem_toValuationSubring hv ht hf 1
    have sg := v.taylorRem_mem_toValuationSubring hv ht hg 1
    have regular : v.evalAt f • v.taylorRem t g 1 ∈ v.toValuationSubring := by
      rw [Algebra.smul_def]
      exact mul_mem (v.algebraMap_mem' _) sg
    have rule : v.taylorRem t (f * g) 1 =
        v.evalAt f • v.taylorRem t g 1 + v.taylorRem t f 1 * g := by
      simp only [Place_taylorCoeff_mul.ProofAuxJetT6.taylorRem_one, v.evalAt_mul hv hf hg,
        map_mul, Algebra.smul_def]
      ring
    rw [coeff_taylorSeries, taylorCoeff_succ_eq_taylorCoeff_taylorRem_one, rule,
      v.taylorCoeff_add hv ht regular (mul_mem sf hg), v.taylorCoeff_smul hv ht sg,
      v.taylorSeries_shift t f, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul,
      ← ih (f := v.taylorRem t f 1) sf, coeff_taylorSeries, coeff_taylorSeries,
        taylorCoeff_succ_eq_taylorCoeff_taylorRem_one]

theorem taylorCoeff_mul
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) (r : ℕ) :
    taylorCoeff v t r (f * g)
      = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, taylorCoeff v t x.1 f * taylorCoeff v t x.2 g
        := by
  have product := congrArg (PowerSeries.coeff r) (v.taylorSeries_mul hv ht hf hg)
  simpa only [PowerSeries.coeff_mul, coeff_taylorSeries] using product

end AlgebraicCurve.Place

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Row i is the evaluation of the requested Taylor coefficient. -/
def jetMatrix {M : ℕ} (P : Fin M → Place K F) (t : Fin M → F) (e : Fin M → ℕ)
    (f : Fin M → F) : Matrix (Fin M) (Fin M) K :=
  Matrix.of fun i => (P i).taylorCoeff (t i) (e i) ∘ f

theorem jetMatrix_apply {M : ℕ} (P : Fin M → Place K F) (t : Fin M → F) (e : Fin M → ℕ)
    (f : Fin M → F) (i j : Fin M) :
    jetMatrix P t e f i j = (P i).taylorCoeff (t i) (e i) (f j) := rfl
@[simp]
theorem jetMatrix_order_zero {M : ℕ} (P : Fin M → Place K F) (t : Fin M → F)
    (f : Fin M → F) :
    jetMatrix P t (fun _ => 0) f = Matrix.of fun i j => (P i).evalAt (f j) := rfl

open Classical in
/-- Count occurrences of a place in the list of jets. -/
def jetMult {M : ℕ} (P : Fin M → Place K F) (v : Place K F) : ℕ :=
  Finset.card {i | P i = v}

/-- Sum the places of the jets with their multiplicities. -/
def jetDivisor {M : ℕ} (P : Fin M → Place K F) : Divisor K F :=
  Finset.univ.sum (fun i => Finsupp.single (P i) 1)

theorem jetDivisor_apply {M : ℕ} (P : Fin M → Place K F) (v : Place K F) :
    jetDivisor P v = (jetMult P v : ℤ) := by
  classical
  rw [jetDivisor, jetMult, FunLike.coe_sum, Finset.sum_apply]
  simp only [Finsupp.single_apply, eq_comm (a := v), Finset.sum_boole]

/-- At each place the chosen orders enumerate distinct rows below the multiplicity. -/
def IsConfluentPattern {M : ℕ} (P : Fin M → Place K F) (t : Fin M → F) (e : Fin M → ℕ) :
    Prop :=
  (∀ i j, P i = P j → t i = t j) ∧
  (∀ i j, P i = P j → e i = e j → i = j) ∧
  ∀ i, e i < jetMult P (P i)

end AlgebraicCurve

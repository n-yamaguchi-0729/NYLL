/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Normalized inertia words on finite coefficient modules

The ordered inertia word in §5 of *Simplifying the Structure Theorem for Absolute
Galois Groups of p-adic Fields* admits an exact finite-power calculation in a
semidirect product. The calculation works over any coefficient ring.
-/

@[expose] public section

namespace JannsenWingberg

open scoped BigOperators

variable {R A T : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Group T]

/-- The action on the multiplicative version of the finite coefficient module. -/
def multiplicativeLinearAction (ρ : T →* A ≃ₗ[R] A) :
    T →* MulAut (Multiplicative A) where
  toFun t := AddEquiv.toMultiplicative (ρ t).toAddEquiv
  map_one' := by
    ext x
    change Multiplicative.ofAdd (ρ 1 x.toAdd) = x
    rw [map_one, one_apply_eq_self]
    exact Multiplicative.ofAdd.apply_symm_apply x
  map_mul' s t := by
    ext x
    change Multiplicative.ofAdd (ρ (s * t) x.toAdd) =
      Multiplicative.ofAdd (ρ s (ρ t x.toAdd))
    rw [map_mul, mul_apply_eq_comp]

/-- The ordered word whose factors are `(b^j • a, τ)` for increasing `j < m`. -/
def finiteInertiaWord (ρ : T →* A ≃ₗ[R] A) (b : R) (τ : T) (a : A) (m : ℕ) :
    Multiplicative A ⋊[multiplicativeLinearAction ρ] T :=
  ((List.range m).map fun j =>
    (⟨Multiplicative.ofAdd (b ^ j • a), τ⟩ :
      Multiplicative A ⋊[multiplicativeLinearAction ρ] T)).prod

/-- Both coordinates of the ordered inertia word. -/
theorem finiteInertiaWord_eq (ρ : T →* A ≃ₗ[R] A) (b : R) (τ : T)
    (a : A) (m : ℕ) :
    finiteInertiaWord ρ b τ a m =
      ⟨Multiplicative.ofAdd (∑ j ∈ Finset.range m, b ^ j • ρ (τ ^ j) a), τ ^ m⟩ := by
  induction m with
  | zero =>
    simp only [finiteInertiaWord, List.range_zero, List.map_nil, List.prod_nil,
      Finset.range_zero, Finset.sum_empty, pow_zero]
    rfl
  | succ m ih =>
    unfold finiteInertiaWord at ih ⊢
    rw [List.prod_range_succ, ih, Finset.sum_range_succ, pow_succ]
    apply SemidirectProduct.ext
    · let S := ∑ j ∈ Finset.range m, b ^ j • ρ (τ ^ j) a
      change Multiplicative.ofAdd (S + ρ (τ ^ m) (b ^ m • a)) =
        Multiplicative.ofAdd (S + b ^ m • ρ (τ ^ m) a)
      rw [LinearEquiv.map_smul]
    · rfl

private theorem sum_range_mul_periodic (f : ℕ → A) (e : ℕ)
    (hf : ∀ i, f (e + i) = f i) (m : ℕ) :
    (∑ i ∈ Finset.range (e * m), f i) = m • ∑ i ∈ Finset.range e, f i := by
  induction m with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty, zero_nsmul]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (e * m) e, Finset.sum_range_add]
    simp only [hf, ih, succ_nsmul, add_comm]

private theorem finiteInertiaWord_mul_length (ρ : T →* A ≃ₗ[R] A) (b : R)
    (τ : T) (a : A) (m n : ℕ) (hb : b ^ m = 1) :
    finiteInertiaWord ρ b τ a (m + n) =
      finiteInertiaWord ρ b τ a m * finiteInertiaWord ρ b τ a n := by
  rw [finiteInertiaWord_eq, finiteInertiaWord_eq, finiteInertiaWord_eq]
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (∑ i ∈ Finset.range (m + n), b ^ i • ρ (τ ^ i) a) =
      Multiplicative.ofAdd
        ((∑ i ∈ Finset.range m, b ^ i • ρ (τ ^ i) a) +
          ρ (τ ^ m) (∑ i ∈ Finset.range n, b ^ i • ρ (τ ^ i) a))
    apply congrArg Multiplicative.ofAdd
    rw [Finset.sum_range_add, map_sum]
    apply congrArg (fun x => (∑ i ∈ Finset.range m, b ^ i • ρ (τ ^ i) a) + x)
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add b, hb, one_mul, pow_add τ, map_mul]
    exact (LinearEquiv.map_smul (ρ (τ ^ m)) (b ^ i) (ρ (τ ^ i) a)).symm
  · exact pow_add τ m n

/-- If `b^m = 1`, repeating a block of length `m` yields the longer inertia word. -/
theorem finiteInertiaWord_pow (ρ : T →* A ≃ₗ[R] A) (b : R) (τ : T) (a : A)
    (m e : ℕ) (hb : b ^ m = 1) :
    finiteInertiaWord ρ b τ a m ^ e = finiteInertiaWord ρ b τ a (m * e) := by
  induction e with
  | zero => simp only [pow_zero, mul_zero, finiteInertiaWord, List.range_zero,
      List.map_nil, List.prod_nil]
  | succ e ih =>
    rw [pow_succ', ih, Nat.mul_succ, Nat.add_comm (m * e) m,
      finiteInertiaWord_mul_length ρ b τ a m (m * e) hb]

/-- Raising the ordered inertia word to the inertia order gives `m` times the
weighted orbit sum in the actual coefficient subgroup. -/
theorem finiteInertiaWord_pow_eq_weighted_sum (ρ : T →* A ≃ₗ[R] A) (b : R)
    (τ : T) (a : A) (m e : ℕ) (hbm : b ^ m = 1) (hbe : b ^ e = 1)
    (hτ : τ ^ e = 1) :
    finiteInertiaWord ρ b τ a m ^ e =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (m • ∑ i ∈ Finset.range e, b ^ i • ρ (τ ^ i) a)) := by
  rw [finiteInertiaWord_pow ρ b τ a m e hbm, finiteInertiaWord_eq]
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd (∑ i ∈ Finset.range (m * e), b ^ i • ρ (τ ^ i) a) =
      Multiplicative.ofAdd (m • ∑ i ∈ Finset.range e, b ^ i • ρ (τ ^ i) a)
    apply congrArg Multiplicative.ofAdd
    rw [Nat.mul_comm m e]
    apply sum_range_mul_periodic
    intro i
    rw [pow_add b, pow_add τ, hbe, hτ, one_mul, one_mul]
  · change τ ^ (m * e) = 1
    rw [Nat.mul_comm, pow_mul, hτ, one_pow]

/-- The weighted inertia average in the coefficient module. -/
def weightedInertiaAverage (ρ : T →* A ≃ₗ[R] A) (b : R) (τ : T)
    (e : ℕ) (invOrder : R) (a : A) : A :=
  invOrder • ∑ j ∈ Finset.range e, b ^ j • ρ (τ ^ j) a

/-- An ordinary power computing the `p`-primary normalization of the finite inertia word.

With `invOrder = 1 / e`, the hypothesis specifies `e * m * k = 1`. Thus the exponent
`e * k` kills the tame coordinate and gives the weighted average.
-/
theorem finiteInertiaWord_normalized (ρ : T →* A ≃ₗ[R] A) (b : R)
    (τ : T) (a : A) (m e k : ℕ) (invOrder : R) (hbm : b ^ m = 1) (hbe : b ^ e = 1)
    (hτ : τ ^ e = 1) (hk : (k : R) * (m : R) = invOrder) :
    finiteInertiaWord ρ b τ a m ^ (e * k) =
      SemidirectProduct.inl (Multiplicative.ofAdd (weightedInertiaAverage ρ b τ e invOrder a)) := by
  rw [pow_mul, finiteInertiaWord_pow_eq_weighted_sum ρ b τ a m e hbm hbe hτ, ← map_pow]
  apply congrArg SemidirectProduct.inl
  change Multiplicative.ofAdd (k • m • ∑ i ∈ Finset.range e, b ^ i • ρ (τ ^ i) a) =
    Multiplicative.ofAdd (weightedInertiaAverage ρ b τ e invOrder a)
  rw [weightedInertiaAverage, ← Nat.cast_smul_eq_nsmul R k, ← Nat.cast_smul_eq_nsmul R m,
    smul_smul, hk]

/-- The inertia average is the identity on the submodule with inertia character `h`. -/
theorem weightedInertiaAverage_eq_self (ρ : T →* A ≃ₗ[R] A) (b h : R) (τ : T)
    (e : ℕ) (invOrder : R) (a : A) (hbh : b * h = 1)
    (hOrder : invOrder * (e : R) = 1) (ha : ρ τ a = h • a) :
    weightedInertiaAverage ρ b τ e invOrder a = a := by
  have hpow (j : ℕ) : ρ (τ ^ j) a = h ^ j • a := by
    induction j with
    | zero => simp only [pow_zero, map_one, one_smul, one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ' τ, map_mul, mul_apply_eq_comp, ih, LinearEquiv.map_smul, ha,
        smul_smul, pow_succ h]
  have hterm (j : ℕ) : b ^ j • ρ (τ ^ j) a = a := by
    rw [hpow, smul_smul, ← mul_pow, hbh, one_pow, one_smul]
  rw [weightedInertiaAverage]
  simp only [hterm, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R e,
    smul_smul, hOrder, one_smul]

private theorem weightedOrbitSum_eigen (ρ : T →* A ≃ₗ[R] A) (b h : R) (τ : T)
    (e : ℕ) (a : A) (hbh : b * h = 1) (hbe : b ^ e = 1) (hτ : τ ^ e = 1) :
    ρ τ (∑ j ∈ Finset.range e, b ^ j • ρ (τ ^ j) a) =
      h • ∑ j ∈ Finset.range e, b ^ j • ρ (τ ^ j) a := by
  let f (j : ℕ) := b ^ j • ρ (τ ^ j) a
  have hfe : f e = f 0 := by
    simp only [f, hbe, hτ, pow_zero]
  have hrotate : (∑ j ∈ Finset.range e, f (j + 1)) = ∑ j ∈ Finset.range e, f j := by
    apply add_right_cancel (b := f 0)
    calc
      (∑ j ∈ Finset.range e, f (j + 1)) + f 0 = ∑ j ∈ Finset.range (e + 1), f j :=
        (Finset.sum_range_succ' f e).symm
      _ = (∑ j ∈ Finset.range e, f j) + f e := Finset.sum_range_succ f e
      _ = (∑ j ∈ Finset.range e, f j) + f 0 := by rw [hfe]
  have hshift (j : ℕ) : ρ τ (f j) = h • f (j + 1) := by
    have hv : h * b = 1 := (mul_comm h b).trans hbh
    simp only [f, LinearEquiv.map_smul, pow_succ' b, pow_succ' τ, map_mul,
      mul_apply_eq_comp, smul_smul, ← mul_assoc, hv, one_mul]
  change ρ τ (∑ j ∈ Finset.range e, f j) = h • ∑ j ∈ Finset.range e, f j
  simp only [map_sum, hshift, ← Finset.smul_sum, hrotate]

/-- Every value of the inertia average satisfies the inertia eigenvector equation. -/
theorem weightedInertiaAverage_eigen (ρ : T →* A ≃ₗ[R] A) (b h : R) (τ : T)
    (e : ℕ) (invOrder : R) (a : A) (hbh : b * h = 1) (hbe : b ^ e = 1)
    (hτ : τ ^ e = 1) :
    ρ τ (weightedInertiaAverage ρ b τ e invOrder a) =
      h • weightedInertiaAverage ρ b τ e invOrder a := by
  rw [weightedInertiaAverage, LinearEquiv.map_smul, weightedOrbitSum_eigen ρ b h τ e a hbh hbe hτ,
    smul_smul, smul_smul, mul_comm invOrder h]

/-- With the inverse inertia order as denominator, the weighted average is idempotent. -/
theorem weightedInertiaAverage_idempotent (ρ : T →* A ≃ₗ[R] A) (b h : R) (τ : T)
    (e : ℕ) (invOrder : R) (a : A) (hbh : b * h = 1) (hbe : b ^ e = 1)
    (hOrder : invOrder * (e : R) = 1) (hτ : τ ^ e = 1) :
    weightedInertiaAverage ρ b τ e invOrder (weightedInertiaAverage ρ b τ e invOrder a) =
      weightedInertiaAverage ρ b τ e invOrder a :=
  weightedInertiaAverage_eq_self ρ b h τ e invOrder _ hbh hOrder
    (weightedInertiaAverage_eigen ρ b h τ e invOrder a hbh hbe hτ)

end JannsenWingberg

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Abel

/-!
# The polynomial inverse on the complement of an odd cup projector

The group-ring unit proof separates the corners where the normalized averaging
projectors are one or zero. The weighted geometric sum gives the inverse on
the zero corner by an identity in the original algebra.
-/

public section

open scoped BigOperators

namespace JannsenWingberg

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

omit [CommRing R] [Algebra R A] in
private theorem nsmul_mul_element (n : ℕ) (x y : A) : (n • x) * y = n • (x * y) :=
  (AddMonoidHom.mulRight y).map_nsmul n x

omit [CommRing R] [Algebra R A] in
private theorem shiftedWeightedPowerSum_mul_sub_one (θ : A) (n : ℕ) :
    (∑ j ∈ Finset.range n, (j + 1) • θ ^ j) * (θ - 1) =
      n • θ ^ n - ∑ j ∈ Finset.range n, θ ^ j := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, zero_nsmul, sub_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ih, nsmul_mul_element,
      mul_sub, ← pow_succ, mul_one, nsmul_sub]
    simp only [succ_nsmul]
    abel

/-- The averaging projector, its fixed relation, and the polynomial inverse of
`θ - 1` in the complementary corner. This works in a noncommutative algebra. -/
theorem inverse_off_averagingProjector (θ : A) (n : ℕ) (w : R)
    (hθ : θ ^ n = 1) (hw : w * (n : R) = 1) :
    let E := w • ∑ j ∈ Finset.range n, θ ^ j
    let T := w • ∑ j ∈ Finset.range n, j • θ ^ j
    E * E = E ∧ (θ - 1) * E = 0 ∧ E * (θ - 1) = 0 ∧
      (θ - 1) * T = 1 - E ∧ T * (θ - 1) = 1 - E ∧
      (θ - 1) * ((1 - E) * T) = 1 - E ∧ ((1 - E) * T) * (θ - 1) = 1 - E := by
  intro E T
  obtain ⟨hleft, hright⟩ :
      (θ - 1) * E = 0 ∧ E * (θ - 1) = 0 := by
    dsimp only [E]
    constructor
    · rw [Algebra.mul_smul_comm, mul_geom_sum, hθ, sub_self, smul_zero]
    · rw [Algebra.smul_mul_assoc, geom_sum_mul, hθ, sub_self, smul_zero]
  have hfixed : θ * E = E := by
    have h := hleft
    rw [sub_mul, one_mul] at h
    exact sub_eq_zero.mp h
  have hpow (k : ℕ) : θ ^ k * E = E := by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, ih, hfixed]
  have hEE : E * E = E := by
    change (w • ∑ j ∈ Finset.range n, θ ^ j) * E = E
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hw, one_smul]
  have hshift :
      (∑ j ∈ Finset.range n, (j + 1) • θ ^ j) =
        (∑ j ∈ Finset.range n, j • θ ^ j) + ∑ j ∈ Finset.range n, θ ^ j := by
    simp only [succ_nsmul, Finset.sum_add_distrib]
  have hweighted := shiftedWeightedPowerSum_mul_sub_one θ n
  rw [hshift, add_mul, geom_sum_mul, hθ, sub_self, add_zero] at hweighted
  have hTR : T * (θ - 1) = 1 - E := by
    change (w • ∑ j ∈ Finset.range n, j • θ ^ j) * (θ - 1) =
      1 - w • ∑ j ∈ Finset.range n, θ ^ j
    rw [Algebra.smul_mul_assoc, hweighted, smul_sub, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hw, one_smul]
  have hcomm : θ * T = T * θ := by
    change θ * (w • ∑ j ∈ Finset.range n, j • θ ^ j) =
      (w • ∑ j ∈ Finset.range n, j • θ ^ j) * θ
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    apply congrArg (w • ·)
    apply Finset.sum_congr rfl
    intro j _
    have h : θ * (j • θ ^ j) = j • (θ * θ ^ j) :=
      (AddMonoidHom.mulLeft θ).map_nsmul _ _
    rw [h, nsmul_mul_element, ← pow_succ θ, ← pow_succ' θ]
  have hTL : (θ - 1) * T = 1 - E := by
    rw [← hTR, mul_sub, sub_mul, one_mul, mul_one, hcomm]
  have hCC : (1 - E) * (1 - E) = 1 - E := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hEE, sub_self, sub_zero]
  refine ⟨hEE, hleft, hright, hTL, hTR, ?_, ?_⟩
  · rw [← mul_assoc, mul_sub, mul_one, hleft, sub_zero, hTL]
  · rw [mul_assoc, hTR, hCC]

end JannsenWingberg

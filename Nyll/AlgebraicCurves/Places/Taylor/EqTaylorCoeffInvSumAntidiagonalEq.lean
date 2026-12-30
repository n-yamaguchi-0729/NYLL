/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Nyll.AlgebraicCurves.Places.Taylor.Taylor

import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Truncated inverses in a local parameter

Multiply a coefficient identity by the Taylor series of the reciprocal.
Associativity removes the original series without solving a recursion.
-/

@[expose] public section

namespace AlgebraicCurves.Places.Proofs.Place_eq_taylorCoeff_inv_of_forall_sum_antidiagonal_eq

open AlgebraicCurve AlgebraicCurve.Place

namespace JetBridge

private theorem coeff_mul_congr {K : Type*} [Field K] {a b c : PowerSeries K} {r : ℕ}
    (agree : ∀ k ≤ r, PowerSeries.coeff k a = PowerSeries.coeff k b) :
    PowerSeries.coeff r (a * c) = PowerSeries.coeff r (b * c) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [agree x.1 (by omega)]

theorem inv_mem_of_evalAt_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {s : F} (hs : s ∈ v.toValuationSubring)
    (hs0 : v.evalAt s ≠ 0) : s⁻¹ ∈ v.toValuationSubring := by
  have order := v.ord_eq_zero_of_evalAt_ne_zero hv hs0
  simpa only [v.integral_iff_order, v.ord_inv, order, neg_zero] using hs

theorem eq_taylorCoeff_inv {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {s : F} (hs : s ∈ v.toValuationSubring) (hs0 : v.evalAt s ≠ 0)
    (m : ℕ) (σ : ℕ → K)
    (hσ : ∀ r, r < m →
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, σ x.1 * taylorCoeff v t x.2 s = if r = 0 then 1
        else 0) :
    ∀ r, r < m → σ r = taylorCoeff v t r s⁻¹ := by
  let series (a : F) : PowerSeries K := PowerSeries.mk fun n => taylorCoeff v t n a
  have nz : s ≠ 0 := by
    intro zero
    apply hs0
    rw [zero, ← map_zero (algebraMap K F), v.evalAt_algebraMap]
  have unit : series s * series s⁻¹ = 1 := by
    ext n
    have mul := taylorCoeff_mul v hv ht hs (inv_mem_of_evalAt_ne_zero v hv hs hs0) n
    rw [mul_inv_cancel₀ nz, ← map_one (algebraMap K F), taylorCoeff_algebraMap] at mul
    simpa only [series, PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      using mul.symm
  intro r bound
  have agree : ∀ k ≤ r, PowerSeries.coeff k (PowerSeries.mk σ * series s) =
      PowerSeries.coeff k 1 := by
    intro k hk
    simpa only [series, PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      using hσ k (hk.trans_lt bound)
  have result := coeff_mul_congr (c := series s⁻¹) agree
  rw [mul_assoc, unit, mul_one, one_mul] at result
  simpa only [series, PowerSeries.coeff_mk] using result

end JetBridge

theorem _root_.AlgebraicCurve.Place.eq_taylorCoeff_inv_of_forall_sum_antidiagonal_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {s : F} (hs : s ∈ v.toValuationSubring) (hs0 : v.evalAt s ≠ 0)
    (m : ℕ) (σ : ℕ → K)
    (hσ : ∀ r, r < m →
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, σ x.1 * taylorCoeff v t x.2 s = if r = 0 then 1
        else 0) :
    ∀ r, r < m → σ r = taylorCoeff v t r s⁻¹ :=
  JetBridge.eq_taylorCoeff_inv v hv ht hs hs0 m σ hσ
end AlgebraicCurves.Places.Proofs.Place_eq_taylorCoeff_inv_of_forall_sum_antidiagonal_eq

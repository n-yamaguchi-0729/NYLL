/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.PowValuationEqValuationNatCastZpow

/-! # Comparing nontrivial values over an algebraic extension of the rationals -/

@[expose] public section

theorem ValuationSubring.exists_valuation_pow_eq_valuation_zpow_of_isAlgebraic
    {F : Type*} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] (O : ValuationSubring F)
    {π₀ : F} (h0 : O.valuation π₀ ≠ 0) (h1 : O.valuation π₀ < 1) {x : F} (hx : x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℤ, O.valuation x ^ m = O.valuation π₀ ^ k := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  let v := O.valuation
  obtain ⟨n, hn, a, ha, hπ⟩ :=
    O.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic (E := ℚ)
      ((v.ne_zero_iff).mp h0)
  change v (π₀ ^ n) = v (algebraMap ℚ F a) at hπ
  rw [map_pow, eq_ratCast] at hπ
  have hv : v (a : F) < 1 := hπ ▸ pow_lt_one₀ zero_le h1 hn.ne'
  obtain ⟨p, hp, hpv⟩ := v.exists_prime_lt_one_of_ratCast_lt_one ha hv
  obtain ⟨z, hz⟩ := v.exists_ratCast_eq_zpow_of_prime hp hpv ha
  have hp0 : 0 < v (p : F) :=
    pos_iff_ne_zero.mpr ((v.ne_zero_iff).mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hzpos : 0 < z := (zpow_lt_one_iff_right_of_lt_one₀ hp0 hpv).mp (hz ▸ hv)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hzpos.le
  have hmpos : 0 < m := by omega
  obtain ⟨r, hr, k, hk⟩ := O.exists_pow_valuation_eq_valuation_natCast_zpow_of_isAlgebraic hp hpv hx
  refine ⟨r * m, Nat.mul_pos hr hmpos, (n : ℤ) * k, ?_⟩
  change v x ^ (r * m) = v π₀ ^ ((n : ℤ) * k)
  calc
    v x ^ (r * m) = (v (p : F) ^ k) ^ m := by rw [pow_mul, hk]
    _ = (v (p : F) ^ z) ^ k := by rw [hm, ← zpow_natCast (v (p : F) ^ k),
      ← zpow_mul, ← zpow_mul, mul_comm k]
    _ = (v π₀ ^ n) ^ k := by rw [← hz, ← hπ]
    _ = v π₀ ^ ((n : ℤ) * k) := by rw [zpow_mul, zpow_natCast]

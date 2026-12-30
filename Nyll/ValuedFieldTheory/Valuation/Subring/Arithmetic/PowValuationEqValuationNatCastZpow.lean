/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Ideal.NatInt
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-! # Rational values of a valuation with a nontrivial rational prime -/

@[expose] public section

namespace Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private def integerPrime : Ideal ℤ :=
  (IsLocalRing.maximalIdeal v.valuationSubring).comap (Int.castRingHom _)

private theorem mem_integerPrime (a : ℤ) :
    a ∈ v.integerPrime ↔ v (a : K) < 1 := by
  change (a : v.valuationSubring) ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ _
  exact v.mem_maximalIdeal_iff

private theorem intCast_le_one (a : ℤ) : v (a : K) ≤ 1 :=
  (v.mem_valuationSubring_iff _).mp (intCast_mem _ a)

private theorem map_intCast_natAbs (a : ℤ) : v (a.natAbs : K) = v (a : K) := by
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · rw [Int.natAbs_natCast, Int.cast_natCast]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]

/-- A nonzero rational element of value less than one detects a rational prime of value
less than one. The prime generates the contraction of the valuation ring's maximal ideal. -/
theorem exists_prime_lt_one_of_ratCast_lt_one [CharZero K] {a : ℚ} (ha : a ≠ 0)
    (hv : v (a : K) < 1) : ∃ p : ℕ, p.Prime ∧ v (p : K) < 1 := by
  have hden : v (a.den : K) ≤ 1 := by simpa only [Int.cast_natCast] using v.intCast_le_one a.den
  have hden0 : v (a.den : K) ≠ 0 := (v.ne_zero_iff).mpr (Nat.cast_ne_zero.mpr a.den_nz)
  rw [Rat.cast_def, map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr hden0)] at hv
  have hm := (v.mem_integerPrime a.num).mpr (hv.trans_le hden)
  have hne : v.integerPrime ≠ ⊥ := by
    intro h
    exact (Rat.num_ne_zero.mpr ha) (Ideal.mem_bot.mp (h ▸ hm))
  have hprime : v.integerPrime.IsPrime := by unfold integerPrime; infer_instance
  obtain ⟨p, hp, hspan⟩ := (Ideal.isPrime_int_iff.mp hprime).resolve_left hne
  refine ⟨p, hp, ?_⟩
  simpa only [Int.cast_natCast] using
    (v.mem_integerPrime (p : ℤ)).mp (hspan.symm ▸ Ideal.mem_span_singleton_self (p : ℤ))

/-- The value of a nonzero rational is an integral power of the value of any rational
prime of value less than one. -/
theorem exists_ratCast_eq_zpow_of_prime [CharZero K] {p : ℕ} (hp : p.Prime)
    (hv : v (p : K) < 1) {a : ℚ} (ha : a ≠ 0) :
    ∃ k : ℤ, v (a : K) = v (p : K) ^ k := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hp'.irreducible
  have hprime : v.integerPrime.IsPrime := by unfold integerPrime; infer_instance
  have hp_mem : (p : ℤ) ∈ v.integerPrime :=
    (v.mem_integerPrime _).mpr (by simpa only [Int.cast_natCast] using hv)
  have hspan : Ideal.span {(p : ℤ)} = v.integerPrime :=
    hmax.eq_of_le hprime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hp_mem)
  have hnat (n : ℕ) (hn : n ≠ 0) : ∃ e : ℕ, v (n : K) = v (p : K) ^ e := by
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have hm' : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
    have hmv : v ((m : ℤ) : K) = 1 := (v.intCast_le_one m).antisymm <| le_of_not_gt fun h =>
      hm' (Ideal.mem_span_singleton.mp (hspan.symm ▸ (v.mem_integerPrime _).mpr h))
    have hmK : v (m : K) = 1 := by simpa only [Int.cast_natCast] using hmv
    exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hmK, mul_one]⟩
  obtain ⟨s, hs⟩ := hnat a.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha))
  obtain ⟨t, ht⟩ := hnat a.den a.den_nz
  refine ⟨(s : ℤ) - t, ?_⟩
  rw [Rat.cast_def, map_div₀, ← v.map_intCast_natAbs, hs, ht,
    zpow_sub₀ ((v.ne_zero_iff).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)), zpow_natCast, zpow_natCast]

end Valuation

theorem ValuationSubring.exists_pow_valuation_eq_valuation_natCast_zpow_of_isAlgebraic
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (A : ValuationSubring K) {p : ℕ} (hp : p.Prime) (hAp : A.valuation (p : K) < 1)
    {x : K} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ, A.valuation x ^ n = A.valuation (p : K) ^ k := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨n, hn, a, ha, h⟩ := A.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic
    (E := ℚ) hx
  obtain ⟨k, hk⟩ := A.valuation.exists_ratCast_eq_zpow_of_prime hp hAp ha
  refine ⟨n, hn, k, ?_⟩
  rw [← map_pow, h, eq_ratCast]
  exact hk

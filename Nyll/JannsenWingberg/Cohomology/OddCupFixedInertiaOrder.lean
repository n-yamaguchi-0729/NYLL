/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.OrderOfElement

/-! # The order bound on an inertia factor fixed by a higher Frobenius -/

public section

namespace JannsenWingberg

/-- If an even Frobenius iterate is the twisted inverse on a dyadic inertia
generator, its order already divides `p² - 1`. This is the order bound that
excludes higher-degree fixed inertia factors in the odd cup calculation. -/
theorem pow_pSq_sub_one_of_evenFrobenius_twistedInverse {G : Type*} [Group G]
    {p r k : ℕ} (hp : Odd p) (hr : Even r) (t h : G)
    (ht : t ^ (2 ^ k) = 1) (hh : h ^ (p - 1) = 1) (hFix : t ^ (p ^ r + 1) = h) :
    t ^ (p ^ 2 - 1) = 1 := by
  have hpPos : 0 < p := hp.pos
  have hpOdd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hpMod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hpFour : p ^ 2 ≡ 1 [MOD 4] := by
    change p ^ 2 % 4 = 1 % 4
    rw [pow_two, Nat.mul_mod]
    rcases hpMod with h | h <;> rw [h]
  have hrFour : p ^ r ≡ 1 [MOD 4] := by
    obtain ⟨j, hj⟩ := hr
    rw [hj, ← two_mul, pow_mul]
    simpa only [one_pow] using hpFour.pow j
  have hMod : (p ^ r + 1) % 4 = 2 := hrFour.add_right 1
  let b := (p ^ r + 1) / 4
  have hExp : p ^ r + 1 = 2 * (2 * b + 1) := by
    have h := Nat.mod_add_div (p ^ r + 1) 4
    rw [hMod] at h
    dsimp only [b]
    omega
  have hOrder : orderOf t ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one ht
  have hCoprime : (orderOf t).Coprime (2 * b + 1) := by
    have hs : (2 : ℕ).Coprime (2 * b + 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact (hs.pow_left k).coprime_dvd_left hOrder
  have hPower : t ^ ((p ^ r + 1) * (p - 1)) = 1 := by rw [pow_mul, hFix, hh]
  have hDvd : orderOf t ∣ (2 * (p - 1)) * (2 * b + 1) := by
    have h := orderOf_dvd_of_pow_eq_one hPower
    rwa [hExp, Nat.mul_assoc, Nat.mul_comm (2 * b + 1), ← Nat.mul_assoc] at h
  have hSmall : orderOf t ∣ 2 * (p - 1) := hCoprime.dvd_of_dvd_mul_right hDvd
  have hEven : 2 ∣ p + 1 := by omega
  have hSquare : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.add_mul, Nat.one_mul, pow_two]
    omega
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [← hSquare]
  exact hSmall.trans (Nat.mul_dvd_mul_right hEven (p - 1))

end JannsenWingberg

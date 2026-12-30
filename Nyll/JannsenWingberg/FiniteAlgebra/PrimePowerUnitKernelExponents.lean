/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

/-! # Reduction-kernel cardinality with the caller's exact prime-power exponents -/

public section

namespace ProCGroups.FiniteAlgebra

/-- With positive lower exponent, the actual units reduction kernel has the
expected cardinality. Both modulus expressions remain the caller's own values. -/
theorem card_unitsMap_kernel_of_positive_exponents
    (p : ℕ) [Fact p.Prime] (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    Nat.card (ZMod.unitsMap (Nat.pow_dvd_pow p hmn)).ker = p ^ (n - m) := by
  have hp : p.Prime := Fact.out
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  let f := ZMod.unitsMap (Nat.pow_dvd_pow p hmn)
  change Nat.card f.ker = p ^ (n - m)
  have hsize := Subgroup.card_ker_mul_card_of_surjective
    (f := f) (ZMod.unitsMap_surjective (Nat.pow_dvd_pow p hmn))
  rw [Nat.card_eq_fintype_card (α := (ZMod (p ^ m))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (p ^ n))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hm, Nat.totient_prime_pow hp hn] at hsize
  have hcancel : Nat.card f.ker * p ^ (m - 1) = p ^ (n - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
      (by simpa only [Nat.mul_assoc] using hsize)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (m - 1))
  rw [hcancel, ← pow_add, show n - m + (m - 1) = n - 1 by omega]

end ProCGroups.FiniteAlgebra

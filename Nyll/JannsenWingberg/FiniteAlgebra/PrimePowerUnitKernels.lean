/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

/-! # Exact sizes of the kernels of reduction between prime-power unit groups -/

public section

namespace ProCGroups.FiniteAlgebra

/-- Dropping `k` levels of positive prime-power units has a kernel of order `p^k`. -/
theorem card_unitsMap_kernel_primePower (p : ℕ) [Fact p.Prime] (k m : ℕ) :
    Nat.card (ZMod.unitsMap
      (Nat.pow_dvd_pow p (show m + 1 ≤ k + m + 1 by omega))).ker = p ^ k := by
  have hp : p.Prime := Fact.out
  let hdiv : p ^ (m + 1) ∣ p ^ (k + m + 1) :=
    Nat.pow_dvd_pow p (by omega)
  let f := ZMod.unitsMap hdiv
  change Nat.card f.ker = p ^ k
  have hsize := Subgroup.card_ker_mul_card_of_surjective (f := f)
    (ZMod.unitsMap_surjective hdiv)
  rw [Nat.card_eq_fintype_card (α := (ZMod (p ^ (m + 1)))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (p ^ (k + m + 1)))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp m, Nat.totient_prime_pow_succ hp (k + m)] at hsize
  have hcancel : Nat.card f.ker * p ^ m = p ^ (k + m) :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
      (by simpa only [Nat.mul_assoc] using hsize)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m)
  rw [hcancel, pow_add]

end ProCGroups.FiniteAlgebra

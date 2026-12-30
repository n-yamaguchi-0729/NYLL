/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.DeepPrincipalUnitNorm
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! # Ramification at a primitive residue-prime root of unity -/

public section

namespace LocalFieldTheory

open DiscreteValuationField.LocalField IsLocalRing
open scoped BigOperators ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

/-- If the local field contains a primitive root of its residue-prime order, the
ramification index is divisible by one less than that prime. The proof uses the
actual normalized valuation and the product of the primitive-root differences. -/
theorem residueCharacteristic_sub_one_dvd_ramificationIndex_of_root {ζ : K}
    (hζ : IsPrimitiveRoot ζ (ofWithZeroValuation (localIntegerValuation K)).residueCharacteristic) :
    ((ofWithZeroValuation (localIntegerValuation K)).residueCharacteristic - 1) ∣
      ramificationIndexOfWithZeroValuation (localIntegerValuation K) := by
  let v := localIntegerValuation K
  let p := (ofWithZeroValuation v).residueCharacteristic
  let e := ramificationIndexOfWithZeroValuation v
  let R := v.valuationSubring
  have hp : p.Prime := (ofWithZeroValuation v).residueCharacteristic_prime
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (ResidueField R) p := (ringChar.eq_iff (R := ResidueField R)).mp rfl
  have hpow : v ζ ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hvζ : v ζ = 1 := (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).mp hpow
  let z : R := ⟨ζ, le_of_eq hvζ⟩
  have hzpow : z ^ p = 1 := Subtype.ext hζ.pow_eq_one
  let rz := residue R z
  have hrz : rz = 1 := by
    have hrpow : rz ^ p = 1 := by rw [← map_pow, hzpow, map_one]
    have hdiff : (rz - 1) ^ p = 0 := by
      rw [sub_pow_char, hrpow, one_pow, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp hdiff)
  have hres : residue R z = 1 := hrz
  have hvalue (i : ℕ) (hi : i < p - 1) : v (1 - ζ ^ (i + 1)) = v (1 - ζ) := by
    let y : R := ∑ j ∈ Finset.range (i + 1), z ^ j
    have hry : residue R y = (i + 1 : ℕ) := by
      simp only [y, map_sum, map_pow, hres, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    have hyne : residue R y ≠ 0 := by
      intro hzero
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
        ((CharP.cast_eq_zero_iff (ResidueField R) p _).mp (hry.symm.trans hzero))
    have hyunit : IsUnit y := (residue_ne_zero_iff_isUnit _).mp hyne
    have hvy : v (y : K) = 1 :=
      (Valuation.integer.integers v).one_of_isUnit hyunit
    have hgeom : (y : K) * (1 - ζ) = 1 - ζ ^ (i + 1) := by
      change ((R.subtype y) * (1 - ζ)) = _
      simp only [y, map_sum, map_pow]
      exact geom_sum_mul_neg ζ (i + 1)
    rw [← hgeom, map_mul, hvy, one_mul]
  have hpadd : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hroot : IsPrimitiveRoot ζ (p - 1 + 1) := hpadd.symm ▸ hζ
  have hprod : (∏ i ∈ Finset.range (p - 1), (1 - ζ ^ (i + 1))) = (p : K) :=
    hroot.prod_one_sub_pow_eq_order.trans (by exact_mod_cast hpadd)
  have hvp : v (p : K) = WithZero.exp (-(e : ℤ)) :=
    valuation_residueCharacteristic_eq_exp_neg_ramificationIndex (localIntegerValuation K)
  have hval : v (p : K) = v (1 - ζ) ^ (p - 1) := by
    have h := congrArg v hprod
    rw [map_prod] at h
    rw [← h, Finset.prod_congr rfl (fun i hi => hvalue i (Finset.mem_range.mp hi))]
    rw [Finset.prod_const, Finset.card_range]
  have ht : v (1 - ζ) ≠ 0 :=
    (v.ne_zero_iff).mpr (sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm)
  have htlt : v (1 - ζ) < 1 := by
    have ht₀ : 1 - z ∈ maximalIdeal R := by
      apply (residue_eq_zero_iff _).mp
      rw [map_sub, map_one, hres, sub_self]
    exact (Valuation.mem_maximalIdeal_iff K v).mp ht₀
  have hlog : WithZero.log (v (1 - ζ)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log ht one_ne_zero]
    exact htlt
  let k := (-WithZero.log (v (1 - ζ))).toNat
  have hk : (k : ℤ) = -WithZero.log (v (1 - ζ)) := Int.toNat_of_nonneg (by omega)
  have hkval : v (1 - ζ) = WithZero.exp (-(k : ℤ)) := by
    rw [hk, neg_neg, WithZero.exp_log ht]
  have he : (e : ℤ) = ((p - 1 : ℕ) : ℤ) * (k : ℤ) := by
    rw [hvp, hkval, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg] at hval
    exact neg_injective (WithZero.exp_injective hval)
  exact ⟨k, by exact_mod_cast he⟩

end LocalFieldTheory

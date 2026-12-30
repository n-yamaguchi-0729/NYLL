/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.FieldTheory.Perfect
public import Nyll.JannsenWingberg.Arithmetic.DeepPrincipalPowers
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnitQuotients

/-! # Principal-unit graded Frobenius below the ramification threshold -/

public section

namespace LocalFieldTheory

open IsLocalRing

/-- At the depth `p * k` below the ramification threshold, every residue class
of a principal unit is represented by a `p`th power from depth `k`. The formula
is expressed in the original valuation ring and its maximal-ideal powers. -/
theorem exists_primePower_mod_succ_of_depth_mul {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    {p k e : ℕ} [Fact p.Prime] [CharP (ResidueField R) p]
    (hprime : (p : R) ∈ maximalIdeal R ^ e) (hBelow : p * k < k + e)
    {b : R} (hb : b ∈ maximalIdeal R ^ (p * k)) :
    ∃ a ∈ maximalIdeal R ^ k, (1 + a) ^ p - (1 + b) ∈ maximalIdeal R ^ (p * k + 1) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan (i : ℕ) : maximalIdeal R ^ i = Ideal.span {π ^ i} := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hspan (p * k) ▸ hb)
  have hf : Function.Surjective (frobenius (ResidueField R) p) :=
    Finite.surjective_of_injective (frobenius_inj (ResidueField R) p)
  obtain ⟨d₀, hd₀⟩ := hf (residue R c)
  obtain ⟨d, hd⟩ := residue_surjective (R := R) d₀
  let a := π ^ k * d
  have ha : a ∈ maximalIdeal R ^ k :=
    (hspan k).symm ▸ Ideal.mem_span_singleton.mpr ⟨d, rfl⟩
  have hcd : d ^ p - c ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    rw [map_sub, map_pow, hd]
    exact sub_eq_zero.mpr hd₀
  have hpb : a ^ p - b ∈ maximalIdeal R ^ (p * k + 1) := by
    change (π ^ k * d) ^ p - b ∈ _
    rw [mul_pow, ← pow_mul, Nat.mul_comm k, hc, ← mul_sub]
    have hπpow : π ^ (p * k) ∈ maximalIdeal R ^ (p * k) :=
      (hspan (p * k)).symm ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa only [pow_succ] using Ideal.mul_mem_mul hπpow hcd
  have hF := one_add_pow_prime_sub_frobenius_mem (maximalIdeal R)
    (Fact.out : p.Prime) hprime ha
  have hF' := Ideal.pow_le_pow_right hBelow hF
  have hsum : (1 + a) ^ p - (1 + b) = ((1 + a) ^ p - 1 - a ^ p) + (a ^ p - b) := by
    abel
  exact ⟨a, ha, hsum.symm ▸ Ideal.add_mem _ hF' hpb⟩

/-- If a unit begins at exact depth `k` below the ramification threshold,
its prime-th power begins at exact depth `p * k`. -/
theorem primePower_sub_one_exact_depth_of_below {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {p k e : ℕ} (hp : p.Prime)
    (hPrime : (p : R) ∈ maximalIdeal R ^ e) (hBelow : p * k < k + e)
    {a : R} (ha : a ∈ maximalIdeal R ^ k) (ha' : a ∉ maximalIdeal R ^ (k + 1)) :
    (1 + a) ^ p - 1 ∈ maximalIdeal R ^ (p * k) ∧
      (1 + a) ^ p - 1 ∉ maximalIdeal R ^ (p * k + 1) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan (i : ℕ) : maximalIdeal R ^ i = Ideal.span {π ^ i} := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hspan k ▸ ha)
  have hπc : ¬ π ∣ c := by
    rintro ⟨d, hd⟩
    apply ha'
    rw [hspan, Ideal.mem_span_singleton]
    exact ⟨d, by rw [hc, hd, pow_succ, mul_assoc]⟩
  have hPow := Ideal.pow_mem_pow ha p
  rw [← pow_mul, Nat.mul_comm k] at hPow
  have hPow' : a ^ p ∉ maximalIdeal R ^ (p * k + 1) := by
    rw [hspan, Ideal.mem_span_singleton]
    rintro ⟨d, h⟩
    apply hπc
    apply (irreducible_iff_prime.mp hπ).dvd_of_dvd_pow (n := p)
    refine ⟨d, mul_left_cancel₀ (pow_ne_zero (p * k) hπ.ne_zero) ?_⟩
    rw [hc, mul_pow, ← pow_mul, Nat.mul_comm k, pow_succ, mul_assoc] at h
    exact h
  let I := maximalIdeal R
  have hF := one_add_pow_prime_sub_frobenius_mem I hp hPrime ha
  have hF' := Ideal.pow_le_pow_right hBelow hF
  let b := (1 + a) ^ p - 1
  have hsum : b = (b - a ^ p) + a ^ p := (sub_add_cancel b (a ^ p)).symm
  constructor
  · rw [show (1 + a) ^ p - 1 = b from rfl, hsum]
    exact (I ^ (p * k)).add_mem (Ideal.pow_le_pow_right (Nat.le_succ _) hF') hPow
  · intro hb
    apply hPow'
    have hd : b - (b - a ^ p) = a ^ p := sub_sub_cancel b (a ^ p)
    exact hd ▸ (I ^ (p * k + 1)).sub_mem hb hF'

open ClassFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

/-- In the actual field power-class group, the principal-unit filtration does not
change at the depths divisible by the residue prime below the ramification cutoff. -/
theorem map_fieldPrincipalUnits_powerClass_eq_succ_mul (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] [Finite (ResidueField 𝒪[K])]
    (p : ℕ+) [Fact (p : ℕ).Prime] [CharP (ResidueField 𝒪[K]) (p : ℕ)] {k e : ℕ}
    (hk : 1 ≤ k) (hprime : ((p : ℕ) : 𝒪[K]) ∈ 𝓂[K] ^ e) (hBelow : (p : ℕ) * k < k + e) :
    (fieldPrincipalUnits K ((p : ℕ) * k)).map (powerClass K p) =
      (fieldPrincipalUnits K ((p : ℕ) * k + 1)).map (powerClass K p) := by
  apply le_antisymm _ (Subgroup.map_mono (Subgroup.map_mono
    (principalUnits_succ_le K ((p : ℕ) * k))))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  let f := integerUnitsToFieldUnits K
  let q := powerClass K p
  let b : 𝒪[K] := (u : 𝒪[K]) - 1
  have hb : b ∈ (𝓂[K] ^ ((p : ℕ) * k) : Ideal 𝒪[K]) := hu
  obtain ⟨a, ha, hp⟩ := exists_primePower_mod_succ_of_depth_mul hprime hBelow hb
  let y := principalUnitOneAddOfMemPow K hk a ha
  let y₀ := y ^ (p : ℕ)
  let w := u / y₀
  have hval : (y₀ : 𝒪[K]) = (1 + a) ^ (p : ℕ) := by
    rw [show (y₀ : 𝒪[K]) = (y : 𝒪[K]) ^ (p : ℕ) from Units.val_pow_eq_pow_val _ _]
    rw [principalUnitOneAddOfMemPow_val]
  have hdiff : (y₀ : 𝒪[K]) - (u : 𝒪[K]) ∈ (𝓂[K] ^ ((p : ℕ) * k + 1) : Ideal 𝒪[K]) := by
    have hUeq : (u : 𝒪[K]) = 1 + b := by dsimp only [b]; abel
    rw [hval, hUeq]
    exact hp
  have hw : w ∈ principalUnits K ((p : ℕ) * k + 1) := by
    rw [mem_principalUnits_iff]
    have he : (w : 𝒪[K]) - 1 = ((u : 𝒪[K]) - (y₀ : 𝒪[K])) * (y₀⁻¹ : 𝒪[K]ˣ) := by
      rw [show w = u * y₀⁻¹ from div_eq_mul_inv _ _, Units.val_mul, sub_mul, Units.mul_inv]
    rw [he, ← neg_sub]
    exact (𝓂[K] ^ ((p : ℕ) * k + 1) : Ideal 𝒪[K]).mul_mem_right _
      ((𝓂[K] ^ ((p : ℕ) * k + 1) : Ideal 𝒪[K]).neg_mem hdiff)
  have hqp : q (f y₀) = 1 := by
    change QuotientGroup.mk' ((powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) (f y₀) = 1
    apply (QuotientGroup.eq_one_iff (N := (powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) _).mpr
    exact ⟨f y, (map_pow f y _).symm⟩
  refine ⟨f w, ⟨w, hw, rfl⟩, ?_⟩
  change q (f (u / y₀)) = q (f u)
  rw [map_div, map_div, hqp, div_one]

end LocalFieldTheory

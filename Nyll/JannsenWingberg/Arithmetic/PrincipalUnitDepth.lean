/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitFrobenius
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnitTopology

/-! # Depths of prime powers below the ramification cutoff -/

public section

namespace LocalFieldTheory

open IsLocalRing

/-- Below the cutoff `p * k`, a `p`th power minus one has exact depth divisible
by `p`, when the residue prime is in the ideal of depth `(p - 1) * k`. -/
theorem dvd_primePower_exact_depth_below_cutoff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {p k i : ℕ} (hp : p.Prime)
    (hprime : (p : R) ∈ maximalIdeal R ^ ((p - 1) * k)) (hi : i < p * k)
    {a : R} (hai : (1 + a) ^ p - 1 ∈ maximalIdeal R ^ i)
    (hai' : (1 + a) ^ p - 1 ∉ maximalIdeal R ^ (i + 1)) : p ∣ i := by
  have ha : a ≠ 0 := by
    intro h
    apply hai'
    rw [h, add_zero, one_pow, sub_self]
    exact (maximalIdeal R ^ (i + 1)).zero_mem
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  let I := maximalIdeal R
  have hspan (j : ℕ) : I ^ j = Ideal.span {π ^ j} := by
    rw [show I = maximalIdeal R from rfl, hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hm : a ∈ I ^ m := by
    rw [hspan, Ideal.mem_span_singleton]
    exact ⟨u, hu.trans (mul_comm _ _)⟩
  have hm' : a ∉ I ^ (m + 1) := by
    rw [hspan, Ideal.mem_span_singleton]
    rintro ⟨s, hs⟩
    apply hπ.not_isUnit
    apply isUnit_of_dvd_unit _ u.isUnit
    refine ⟨s, mul_left_cancel₀ (pow_ne_zero m hπ.ne_zero) ?_⟩
    calc
      π ^ m * (u : R) = a := (hu.trans (mul_comm _ _)).symm
      _ = π ^ m * (π * s) := by rw [hs, pow_succ, mul_assoc]
  have hmul (j : ℕ) : p * j = (p - 1) * j + j := by
    calc
      _ = (p - 1 + 1) * j := by rw [Nat.sub_add_cancel hp.one_lt.le]
      _ = _ := by rw [Nat.add_mul, one_mul]
  by_cases hmk : m < k
  · have hBelow : p * m < m + (p - 1) * k := by
      rw [hmul]
      have := Nat.mul_lt_mul_of_pos_left hmk (Nat.sub_pos_of_lt hp.one_lt)
      omega
    obtain ⟨hlo, hhi⟩ := primePower_sub_one_exact_depth_of_below hp hprime hBelow hm hm'
    have hi₁ : i ≤ p * m := by
      by_contra! h
      exact hhi (Ideal.pow_le_pow_right h hai)
    have hi₂ : p * m ≤ i := by
      by_contra! h
      exact hai' (Ideal.pow_le_pow_right h hlo)
    exact ⟨m, Nat.le_antisymm hi₁ hi₂⟩
  · have hkm : k ≤ m := Nat.le_of_not_gt hmk
    have hF := one_add_pow_prime_sub_frobenius_mem I hp hprime hm
    have hF' : (1 + a) ^ p - 1 - a ^ p ∈ I ^ (p * k) := by
      apply Ideal.pow_le_pow_right _ hF
      rw [hmul]
      omega
    have haPow : a ^ p ∈ I ^ (p * k) := by
      have h := Ideal.pow_mem_pow hm p
      rw [← pow_mul, Nat.mul_comm m] at h
      exact Ideal.pow_le_pow_right (Nat.mul_le_mul_left p hkm) h
    have hsum := (I ^ (p * k)).add_mem hF' haPow
    rw [sub_add_cancel] at hsum
    exact False.elim (hai' (Ideal.pow_le_pow_right hi hsum))

open LocalFieldTheory.IsNonarchimedeanLocalField
open ClassFieldTheory
open scoped ValuativeRel

/-- At a depth below the cutoff not divisible by `p`, a field unit that is already
a `p`th power has zero image in the actual principal-unit graded quotient. -/
theorem fieldPrincipalUnits_inf_primePowers_le_succ (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] {p k i : ℕ} (hp : p.Prime)
    (hprime : (p : 𝒪[K]) ∈ (𝓂[K] ^ ((p - 1) * k) : Ideal 𝒪[K]))
    (hi : i < p * k) (hpi : ¬ p ∣ i) :
    fieldPrincipalUnits K i ⊓ (powMonoidHom p : Kˣ →* Kˣ).range ≤
      fieldPrincipalUnits K (i + 1) := by
  let f := integerUnitsToFieldUnits K
  let v := ValuativeRel.valuation K
  rintro _ ⟨⟨u, hu, rfl⟩, ⟨y, hy⟩⟩
  change y ^ p = f u at hy
  have hvu : v ((f u : Kˣ) : K) = 1 :=
    (mem_localBaseUnitSubgroup_iff_valuation_eq_one K (f u)).mp ⟨u, rfl⟩
  have hpow : v (y : K) ^ p = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hy]
    exact hvu
  have hvy : v (y : K) = 1 := (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).mp hpow
  obtain ⟨z, hz⟩ := (mem_localBaseUnitSubgroup_iff_valuation_eq_one K y).mpr hvy
  have huz : u = z ^ p := integerUnitsToFieldUnits_injective K (by
    change f u = f (z ^ p)
    rw [map_pow, hz, hy])
  refine ⟨u, ?_, rfl⟩
  by_contra hn
  let a : 𝒪[K] := (z : 𝒪[K]) - 1
  have hzVal : 1 + a = (z : 𝒪[K]) := by dsimp only [a]; abel
  have huVal : (1 + a) ^ p - 1 = (u : 𝒪[K]) - 1 := by
    rw [hzVal, huz, Units.val_pow_eq_pow_val]
  change (u : 𝒪[K]) - 1 ∈ (𝓂[K] ^ i : Ideal 𝒪[K]) at hu
  change (u : 𝒪[K]) - 1 ∉ (𝓂[K] ^ (i + 1) : Ideal 𝒪[K]) at hn
  rw [← huVal] at hu hn
  exact hpi (dvd_primePower_exact_depth_below_cutoff hp hprime hi hu hn)

/-- At a depth below the cutoff not divisible by the residue prime, passing to
power classes identifies the original graded unit quotient with its image. -/
noncomputable def principalUnitGradedPowerClassEquiv (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] (p : ℕ+) {k i : ℕ} (hp : (p : ℕ).Prime)
    (hprime : ((p : ℕ) : 𝒪[K]) ∈ (𝓂[K] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[K]))
    (hi : i < (p : ℕ) * k) (hpi : ¬ (p : ℕ) ∣ i) :
    let U := fieldPrincipalUnits K i
    let U' := fieldPrincipalUnits K (i + 1)
    let C := U.map (powerClass K p)
    let C' := U'.map (powerClass K p)
    U ⧸ U'.subgroupOf U ≃* C ⧸ C'.subgroupOf C := by
  intro U U' C C'
  let q := powerClass K p
  have hle : U' ≤ U := Subgroup.map_mono (principalUnits_succ_le K i)
  let f : U →* C := (q.comp U.subtype).codRestrict C (fun x => ⟨x.val, x.property, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨z, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let r := (QuotientGroup.mk' (C'.subgroupOf C)).comp f
  have hr : Function.Surjective r := (QuotientGroup.mk'_surjective _).comp hf
  have hker : U'.subgroupOf U = r.ker := by
    ext x
    change x.val ∈ U' ↔ ((f x : C) : C ⧸ C'.subgroupOf C) = 1
    rw [QuotientGroup.eq_one_iff]
    change x.val ∈ U' ↔ q x.val ∈ C'
    constructor
    · exact fun hx => ⟨x.val, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hdivU : x.val / y ∈ U := U.div_mem x.property (hle hy)
      have hval : q (x.val / y) = 1 := by rw [map_div, hyx, div_self']
      have hpow : x.val / y ∈ (powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range :=
        (QuotientGroup.eq_one_iff (N := (powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) _).mp
          hval
      have hz := fieldPrincipalUnits_inf_primePowers_le_succ K hp hprime hi hpi ⟨hdivU, hpow⟩
      exact div_mul_cancel x.val y ▸ U'.mul_mem hz hy
  exact QuotientGroup.liftEquiv _ hr hker

/-- The comparison sends the class of a principal unit to the quotient class of its original
power class. -/
theorem principalUnitGradedPowerClassEquiv_mk (K : Type*) [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] (p : ℕ+) {k i : ℕ} (hp : (p : ℕ).Prime)
    (hprime : ((p : ℕ) : 𝒪[K]) ∈ (𝓂[K] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[K]))
    (hi : i < (p : ℕ) * k) (hpi : ¬ (p : ℕ) ∣ i) (u : fieldPrincipalUnits K i) :
    let C := (fieldPrincipalUnits K i).map (powerClass K p)
    let C' := (fieldPrincipalUnits K (i + 1)).map (powerClass K p)
    principalUnitGradedPowerClassEquiv K p hp hprime hi hpi (QuotientGroup.mk u) =
      (QuotientGroup.mk (⟨powerClass K p u.val, ⟨u.val, u.property, rfl⟩⟩ : C) :
        C ⧸ C'.subgroupOf C) := by
  rfl

end LocalFieldTheory

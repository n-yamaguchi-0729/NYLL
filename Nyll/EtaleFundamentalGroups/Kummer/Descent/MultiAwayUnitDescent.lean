/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.Descent.Unit

/-!
# Unit descent from a multi-boundary complement

The factors that become units on a localized chart cancel directly.
Only the remaining prime factors require nondivisibility.
-/

public section

namespace EtaleFundamentalGroups.Kummer

open scoped BigOperators

universe u v w

/-- Remove a finite family of prime-or-unit factors from the right side of a
divisibility relation.  Nondivisibility is required only for the prime
factors; unit factors cancel directly. -/
private theorem dvd_left_of_dvd_mul_finsetProduct_of_prime_or_unit
    {R : Type u} [CommRing R] [IsDomain R]
    {ι : Type w} (s : Finset ι) (t : ι → R) {a b : R}
    (ht : ∀ i ∈ s, Prime (t i) ∨ IsUnit (t i))
    (hta : ∀ i ∈ s, Prime (t i) → ¬ t i ∣ a)
    (h : a ∣ b * ∏ i ∈ s, t i) :
    a ∣ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, mul_one] using h
  | @insert i s hi ih =>
      apply ih
      · intro j hj
        exact ht j (Finset.mem_insert_of_mem hj)
      · intro j hj hjPrime
        exact hta j (Finset.mem_insert_of_mem hj) hjPrime
      · have h' : a ∣ (b * ∏ j ∈ s, t j) * t i := by
          rw [Finset.prod_insert hi, mul_comm (t i), ← mul_assoc] at h
          exact h
        rcases ht i (Finset.mem_insert_self i s) with hiPrime | hiUnit
        · exact
            (hiPrime.left_dvd_or_dvd_right_of_dvd_mul (by
              rw [mul_comm] at h'
              exact h')).resolve_left
              (hta i (Finset.mem_insert_self i s) hiPrime)
        · exact hiUnit.dvd_mul_right.mp h'

/--
Let `S` be obtained by inverting a product whose factors are each prime or a
unit.  If `a` is divisible by none of the prime factors and becomes a unit
in `S`, then it was already a unit.
-/
theorem isUnit_of_isUnit_algebraMap_away_finsetProduct_of_prime_or_unit
    {R : Type u} {S : Type v} {ι : Type w}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    (s : Finset ι) (t : ι → R)
    [IsLocalization.Away (∏ i ∈ s, t i) S]
    {a : R} (ht : ∀ i ∈ s, Prime (t i) ∨ IsUnit (t i))
    (hta : ∀ i ∈ s, Prime (t i) → ¬ t i ∣ a)
    (ha : IsUnit (algebraMap R S a)) :
    IsUnit a := by
  obtain ⟨m, ham⟩ :=
    (IsLocalization.Away.algebraMap_isUnit_iff (∏ i ∈ s, t i)).mp ha
  induction m with
  | zero =>
      exact isUnit_of_dvd_one (by simpa only [pow_zero] using ham)
  | succ m ih =>
      apply ih
      exact
        dvd_left_of_dvd_mul_finsetProduct_of_prime_or_unit
          s t ht hta (b := (∏ i ∈ s, t i) ^ m) (by
            simpa only [pow_succ] using ham)

/--
Characteristic zero along every surviving prime component supplies the
nondivisibility needed to descend a positive natural-number unit.  Boundary
components which became units after localization require no residue
characteristic hypothesis.
-/
theorem isUnit_natCast_of_isUnit_algebraMap_away_finsetProduct_of_prime_or_unit
    {R : Type u} {S : Type v} {ι : Type w}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    (s : Finset ι) (t : ι → R)
    [IsLocalization.Away (∏ i ∈ s, t i) S]
    (ht : ∀ i ∈ s, Prime (t i) ∨ IsUnit (t i))
    (hCharZero : ∀ i ∈ s, Prime (t i) →
      CharZero (R ⧸ Ideal.span {t i}))
    {n : ℕ} (hn : 0 < n)
    (hnS : IsUnit (algebraMap R S (n : R))) :
    IsUnit (n : R) := by
  apply
    isUnit_of_isUnit_algebraMap_away_finsetProduct_of_prime_or_unit
      (R := R) (S := S) s t ht
  · intro i hi hiPrime
    let : CharZero (R ⧸ Ideal.span {t i}) :=
      hCharZero i hi hiPrime
    exact not_dvd_natCast_of_charZero_quotient n hn
  · exact hnS

/--
Let `S` be obtained by inverting a finite product of prime elements.  An
element divisible by none of those primes was already a unit if its image is
a unit in `S`.
-/
theorem isUnit_of_isUnit_algebraMap_away_finsetProduct_of_primes_of_not_dvd
    {R : Type u} {S : Type v} {ι : Type w}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    (s : Finset ι) (t : ι → R)
    [IsLocalization.Away (∏ i ∈ s, t i) S]
    {a : R} (ht : ∀ i ∈ s, Prime (t i))
    (hta : ∀ i ∈ s, ¬ t i ∣ a)
    (ha : IsUnit (algebraMap R S a)) :
    IsUnit a := by
  exact isUnit_of_isUnit_algebraMap_away_finsetProduct_of_prime_or_unit
    s t (fun i hi => .inl (ht i hi)) (fun i hi _ => hta i hi) ha

/--
For a positive natural number, characteristic zero on every boundary
component supplies all nondivisibility inputs needed by multi-boundary unit
descent.
-/
theorem isUnit_natCast_of_isUnit_algebraMap_away_finsetProduct
    {R : Type u} {S : Type v} {ι : Type w}
    [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    (s : Finset ι) (t : ι → R)
    [IsLocalization.Away (∏ i ∈ s, t i) S]
    (ht : ∀ i ∈ s, Prime (t i))
    (hCharZero : ∀ i ∈ s, CharZero (R ⧸ Ideal.span {t i}))
    {n : ℕ} (hn : 0 < n)
    (hnS : IsUnit (algebraMap R S (n : R))) :
    IsUnit (n : R) := by
  exact isUnit_natCast_of_isUnit_algebraMap_away_finsetProduct_of_prime_or_unit
    s t (fun i hi => .inl (ht i hi)) (fun i hi _ => hCharZero i hi) hn hnS

end EtaleFundamentalGroups.Kummer

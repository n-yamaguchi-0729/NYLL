/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.Ring.RingNF
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-!
# Polynomial representatives modulo two principal ideals
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsLocalRing_exists_forall_sub_sum_mem_span_pair_of_prime_of_not_associated

open IsLocalRing


private theorem isUnit_right_of_prime_dvd_left {R : Type*} [CommRing R] [IsLocalRing R]
    {p a b : R} (hp : Prime p) (hab : p = a * b) (hpa : p ∣ a) : IsUnit b := by
  by_contra hb
  obtain ⟨d, hd⟩ := hpa
  have hu : IsUnit (1 - d * b) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      (Ideal.mul_mem_left _ d ((mem_maximalIdeal b).mpr hb))
  apply hp.ne_zero (hu.mul_left_eq_zero.mp ?_)
  rw [mul_sub, mul_one, ← mul_assoc, ← hd, ← hab, sub_self]

private theorem isUnit_right_of_prime_eq_mul {R : Type*} [CommRing R] [IsLocalRing R]
    {p a b : R} (hp : Prime p) (hab : p = a * b) (ha : ¬ IsUnit a) : IsUnit b := by
  obtain hd | hd := hp.dvd_or_dvd (show p ∣ a * b from hab ▸ dvd_rfl)
  · exact isUnit_right_of_prime_dvd_left hp hab hd
  · exact (ha (isUnit_right_of_prime_dvd_left hp (hab.trans (mul_comm a b)) hd)).elim

private theorem maximalIdeal_singleton_quotient {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)] {a t : R}
    (hm : maximalIdeal R = Ideal.span {a, t}) (ha : a ∈ I) :
    maximalIdeal (R ⧸ I) = Ideal.span {Ideal.Quotient.mk I t} := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective, hm, Ideal.span_insert, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, Ideal.Quotient.eq_zero_iff_mem.mpr ha, Ideal.span_singleton_zero,
      bot_sup_eq,
    Ideal.map_span, Set.image_singleton]

theorem _root_.IsLocalRing.exists_forall_sub_sum_mem_span_pair_of_prime_of_not_associated
    {A : Type*} [CommRing A] [IsLocalRing A]
    (ϖ : A) (_hϖ : maximalIdeal A = Ideal.span {ϖ})
    {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (φ : Polynomial A →+* S)
    (hm : maximalIdeal S = Ideal.span {φ (Polynomial.C ϖ), φ Polynomial.X})
    (hprime : Prime (φ (Polynomial.C ϖ)))
    (χ₀ : S →+* ResidueField A) (hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
    (hχ₀C : ∀ a : A, χ₀ (φ (Polynomial.C a)) = IsLocalRing.residue A a)
    (p : S) (hp : Prime p) (hpϖ : ¬ Associated p (φ (Polynomial.C ϖ))) :
    ∃ n : ℕ, ∀ x : S, ∃ c : Fin n → A,
      x - ∑ i, φ (Polynomial.C (c i)) * φ Polynomial.X ^ (i : ℕ) ∈
        Ideal.span {p, φ (Polynomial.C ϖ)} := by
  let a := φ (Polynomial.C ϖ)
  let t := φ Polynomial.X
  let I : Ideal S := Ideal.span {a}
  let J : Ideal S := Ideal.span {p, a}
  let q := Ideal.Quotient.mk I
  let j := Ideal.Quotient.mk J
  let R := S ⧸ I
  let Q := S ⧸ J
  have hIJ : I ≤ J := Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  have hJmax : J ≤ maximalIdeal S := by
    refine Ideal.span_le.mpr ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact (mem_maximalIdeal _).mpr hp.not_isUnit
    · exact (mem_maximalIdeal _).mpr hprime.not_isUnit
  have hJne : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hJmax
  let : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top hJne hIJ)
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hJne
  let : IsLocalRing R := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsLocalRing Q := IsLocalRing.of_surjective' j Ideal.Quotient.mk_surjective
  have hpq : q p ≠ 0 := by
    intro hz
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨u, rfl⟩ := isUnit_right_of_prime_eq_mul hp hd hprime.not_isUnit
    exact hpϖ ⟨u⁻¹, by rw [hd, mul_assoc, Units.mul_inv, mul_one]⟩
  have hR := maximalIdeal_singleton_quotient I hm (Ideal.subset_span rfl)
  obtain ⟨n, u, hu, hEq⟩ := IsLocalRing.exists_eq_unit_mul_pow_of_maximalIdeal_eq_span hR hpq
  let factor : R →+* Q := Ideal.Quotient.factor hIJ
  have hdvd : q p ∣ (q t) ^ n := by
    rw [hEq, hu.mul_left_dvd]
  have hzero : factor (q p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  have hnil : (j t) ^ n = 0 := by
    have hd := map_dvd factor hdvd
    rw [hzero, zero_dvd_iff, map_pow] at hd
    exact hd
  let α := j.comp (φ.comp Polynomial.C)
  have hJker : J ≤ RingHom.ker χ₀ := hJmax.trans_eq hχ₀.symm
  let ρ : Q →+* ResidueField A :=
    Ideal.Quotient.lift J χ₀ (fun _ hz ↦ RingHom.mem_ker.mp (hJker hz))
  let : IsLocalHom j := IsLocalHom.of_surjective j Ideal.Quotient.mk_surjective
  have hρ : RingHom.ker ρ = maximalIdeal Q := by
    apply Ideal.comap_injective_of_surjective j Ideal.Quotient.mk_surjective
    have hcomp : ρ.comp j = χ₀ := RingHom.ext fun _ ↦ rfl
    rw [RingHom.comap_ker, hcomp, hχ₀, IsLocalRing.maximalIdeal_comap]
  have hQ := maximalIdeal_singleton_quotient J hm (hIJ (Ideal.subset_span rfl))
  have hρα (c : A) : ρ (α c) = residue A c := hχ₀C c
  have expand (k : ℕ) (y : Q) : ∃ (c : Fin k → A) (z : Q),
      y = (∑ i, α (c i) * (j t) ^ (i : ℕ)) + (j t) ^ k * z := by
    induction k generalizing y with
    | zero =>
      exact ⟨Fin.elim0, y, by rw [Fin.sum_univ_zero, pow_zero, one_mul, zero_add]⟩
    | succ k ih =>
      obtain ⟨c₀, hc₀⟩ := residue_surjective (ρ y)
      have hz : y - α c₀ ∈ Ideal.span {j t} := by
        rw [← hQ, ← hρ, RingHom.mem_ker, map_sub, hρα, hc₀, sub_self]
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨c, z, h⟩ := ih b
      refine ⟨Fin.cons c₀ c, z, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ]
      have hsum : (∑ i, α (c i) * (j t) ^ (i : ℕ)) * j t =
          ∑ i, α (c i) * ((j t) ^ (i : ℕ) * j t) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [sub_eq_iff_eq_add.mp hb.symm, h, add_mul, hsum]
      ring
  refine ⟨n, fun x ↦ ?_⟩
  obtain ⟨c, z, hz⟩ := expand n (j x)
  refine ⟨c, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change j (x - ∑ i, φ (Polynomial.C (c i)) * t ^ (i : ℕ)) = 0
  rw [map_sub, map_sum, sub_eq_zero, hz, hnil, zero_mul, add_zero]
  simp only [map_mul, map_pow]
  rfl
end IsLocalRing_exists_forall_sub_sum_mem_span_pair_of_prime_of_not_associated
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation

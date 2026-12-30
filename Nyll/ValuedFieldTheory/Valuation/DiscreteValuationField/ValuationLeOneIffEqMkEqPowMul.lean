/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The discrete valuation at the kernel of a specialization

The factorization assumption makes the kernel principal and turns its
localization into a DVR. The adic valuation of its closed point has the
requested normalization. Specialization extends by the localization
universal property.
-/

@[expose] public section

universe u v

open WithZero IsLocalRing IsDedekindDomain

private theorem kernel_parameter {M K : Type*} [CommRing M] [Field K]
    (φ : M →+* K) (t : M) (ht : φ t = 0)
    (hfac : ∀ F : M, F ≠ 0 → ∃ (n : ℕ) (G : M), F = t ^ n * G ∧ φ G ≠ 0) :
    RingHom.ker φ = Ideal.span {t} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  intro x hx
  by_cases h : x = 0
  · rw [h]; exact Ideal.zero_mem _
  obtain ⟨n, y, rfl, hy⟩ := hfac x h
  cases n with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact (hy hx).elim
  | succ n =>
    exact Ideal.mem_span_singleton.mpr ⟨t ^ n * y, by rw [pow_succ', mul_assoc]⟩

/-- The normalized valuation of a principal specialization with finite orders. -/
theorem Valuation.exists_le_one_iff_exists_eq_mk_of_forall_exists_eq_pow_mul
    (M : Type u) [CommRing M] [IsDomain M] (K : Type v) [Field K]
    (φ : M →+* K) (t : M) (ht0 : t ≠ 0) (ht : φ t = 0)
    (hfac : ∀ F : M, F ≠ 0 → ∃ (n : ℕ) (G : M), F = t ^ n * G ∧ φ G ≠ 0) :
    ∃ v : Valuation (FractionRing M) ℤᵐ⁰,
      (∀ x : FractionRing M, v x ≤ 1 ↔
        ∃ (a b : M) (hb : b ∈ nonZeroDivisors M), φ b ≠ 0 ∧ x = Localization.mk a ⟨b, hb⟩) ∧
      (∀ (a b : M) (hb : b ∈ nonZeroDivisors M), φ b ≠ 0 →
        (v (Localization.mk a ⟨b, hb⟩ : FractionRing M) < 1 ↔ φ a = 0)) ∧
      v (algebraMap M (FractionRing M) t) = exp (-1) ∧
      ∃ ψ : ↥v.valuationSubring →+* K, ∀ (x : ↥v.valuationSubring) (a b : M) (hb : b ∈
        nonZeroDivisors M), φ b ≠ 0 →
        (x : FractionRing M) = Localization.mk a ⟨b, hb⟩ → ψ x = φ a / φ b := by
  let L := FractionRing M
  let P := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  let B := Localization.subalgebra.ofField L P.primeCompl P.primeCompl_le_nonZeroDivisors
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B P
  have : IsFractionRing B L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl B L
  let i := algebraMap M B
  have hi (a : M) : algebraMap B L (i a) = algebraMap M L a :=
    (IsScalarTower.algebraMap_apply M B L a).symm
  have hπ : i t ≠ 0 := by
    intro h
    apply ht0
    apply IsFractionRing.injective M L
    rw [← hi, h, map_zero, map_zero]
  have hm : maximalIdeal B = Ideal.span {i t} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B]
    have he : P = Ideal.span {t} := kernel_parameter φ t ht hfac
    exact (congrArg (Ideal.map i) he).trans (by rw [Ideal.map_span, Set.image_singleton])
  have hu (b : M) (hb : φ b ≠ 0) : IsUnit (i b) :=
    IsLocalization.map_units B (⟨b, hb⟩ : P.primeCompl)
  have : IsDiscreteValuationRing B := by
    apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    refine ⟨i t, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ hπ hm, ?_⟩
    intro x hx
    obtain ⟨⟨a, d⟩, he⟩ := IsLocalization.surj P.primeCompl x
    change x * i d = i a at he
    have hd := IsLocalization.map_units B d
    have ha : a ≠ 0 := fun ha ↦ (mul_ne_zero hx hd.ne_zero)
      (he.trans (by rw [ha, map_zero]))
    obtain ⟨n, y, hy, hφy⟩ := hfac a ha
    rw [hy, map_mul, map_pow] at he
    refine ⟨n, (associated_mul_unit_left (i t ^ n) (i y) (hu y hφy)).symm.trans ?_⟩
    rw [← he]
    exact associated_mul_unit_left _ _ hd
  let q : HeightOneSpectrum B :=
    ⟨maximalIdeal B, inferInstance, fun h ↦ hπ (by
      have hmem := Ideal.subset_span (Set.mem_singleton (i t))
      rw [← hm, h] at hmem
      exact hmem)⟩
  have hmem (a : M) : i a ∈ q.asIdeal ↔ φ a = 0 :=
    IsLocalization.AtPrime.to_map_mem_maximal_iff B P a
  have inside (x : L) (hx : q.valuation L x ≤ 1) : x ∈ B := by
    obtain ⟨a, d, he⟩ := q.exists_primeCompl_mul_eq_of_integer x hx
    have hd : IsUnit (d : B) := by
      by_contra hn
      exact d.property ((IsLocalRing.mem_maximalIdeal _).mpr hn)
    obtain ⟨u, hu⟩ := hd
    suffices h : ((a * ↑u⁻¹ : B) : L) = x by exact h ▸ (a * ↑u⁻¹ : B).property
    change algebraMap B L (a * ↑u⁻¹) = x
    rw [map_mul, ← he, mul_assoc, ← map_mul, ← hu, Units.mul_inv, map_one, mul_one]
  have hd (b : M) (hb : φ b ≠ 0) : algebraMap M L b ≠ 0 := by
    rw [← hi]
    exact ((hu b hb).map (algebraMap B L)).ne_zero
  have value (a b : M) (hb : b ∈ nonZeroDivisors M) (h : φ b ≠ 0) :
      q.valuation L (Localization.mk a ⟨b, hb⟩) = q.valuation L (algebraMap B L (i a)) := by
    rw [Localization.mk_eq_mk'_apply, IsFractionRing.mk'_eq_div, map_div₀, ← hi, ← hi,
      (q.valuation_eq_one_iff_notMem (K := L)).mpr ((hmem b).not.mpr h), div_one]
  refine ⟨q.valuation L, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj P.primeCompl (⟨x, inside x hx⟩ : B)
      have hb : φ b ≠ 0 := b.property
      refine ⟨a, b, P.primeCompl_le_nonZeroDivisors b.property, hb, ?_⟩
      rw [Localization.mk_eq_mk'_apply, IsFractionRing.mk'_eq_div, eq_div_iff (hd _ hb)]
      change (⟨x, inside x hx⟩ : B) * i b = i a at he
      rw [← hi, ← hi, ← he, map_mul]
      rfl
    · rintro ⟨a, b, hb, h, rfl⟩
      rw [value a b hb h]
      exact q.valuation_le_one (K := L) _
  · intro a b hb h
    rw [value a b hb h, q.valuation_lt_one_iff_mem, hmem]
  · rw [← hi, q.valuation_of_algebraMap]
    exact q.intValuation_singleton hπ hm
  · let j : (q.valuation L).valuationSubring →+* B :=
      Subring.inclusion (show (q.valuation L).valuationSubring.toSubring ≤ B.toSubring from
        fun x hx ↦ inside x hx)
    have hs (b : P.primeCompl) : IsUnit (φ b) := isUnit_iff_ne_zero.mpr b.property
    let g : B →+* K := IsLocalization.lift hs
    have hg (a : M) : g (i a) = φ a := IsLocalization.lift_eq (S := B) hs a
    refine ⟨g.comp j, ?_⟩
    intro x a b hb h he
    rw [Localization.mk_eq_mk'_apply, IsFractionRing.mk'_eq_div, eq_div_iff (hd _ h)] at he
    have he' : j x * i b = i a := by
      apply IsFractionRing.injective B L
      rw [map_mul, hi, hi]
      exact he
    rw [RingHom.comp_apply, eq_div_iff h, ← hg b, ← map_mul, he', hg]

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Nyll.SchemeTheory.RingTheory.Localization.InertiaDegree
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex

/-! # Exhausting the primes of a discrete valuation ring's normalization -/

@[expose] public section

open IsDedekindDomain IsLocalRing

/-- If lower bounds for the residue degrees already account for the extension degree, the listed
primes exhaust the fiber and all ramification indices are one. -/
theorem
  IsDiscreteValuationRing.primesOver_integralClosure_eq_range_of_finrank_le_sum_inertiaDeg
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {F : Type*} [Field F] [Algebra O F] [FaithfulSMul O F]
    (E : Type*) [Field E] [Algebra O E] [IsFractionRing O E] [Algebra E F]
    [IsScalarTower O E F] [FiniteDimensional E F] [Algebra.IsSeparable E F]
    [IsDedekindDomain ↥(integralClosure O F)] [Module.Finite O ↥(integralClosure O F)]
    [IsFractionRing ↥(integralClosure O F) F]
    {ι : Type*} [Fintype ι] (𝔓 : ι → Ideal ↥(integralClosure O F))
    [hprime : ∀ i, (𝔓 i).IsPrime] (h0 : ∀ i, 𝔓 i ≠ ⊥) [hover : ∀ i, (𝔓 i).LiesOver
      (IsLocalRing.maximalIdeal O)]
    (hinj : Function.Injective 𝔓)
    (d : ι → ℕ) (hd : ∀ i, d i ≤ (𝔓 i).inertiaDeg O) (hsum : Module.finrank E F ≤ ∑ i, d i) :
    (IsLocalRing.maximalIdeal O).primesOver ↥(integralClosure O F) = Set.range 𝔓 ∧
    (∀ i, (𝔓 i).ramificationIdx O = 1) ∧
    (∀ i, (𝔓 i).inertiaDeg O = d i) ∧
    (∑ i, d i = Module.finrank E F) ∧
    (∀ V' : ValuationSubring F, V' ≠ ⊤ → (∀ x : O, algebraMap O F x ∈ V') →
        (∀ x ∈ IsLocalRing.maximalIdeal O, algebraMap O F x ∈ V'.nonunits) →
        ∃ i, V' = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F ⟨𝔓 i, hprime i, h0
          i⟩) ∧
    (∀ i, ∀ ϖ : O, Irreducible ϖ → ∀ x ∈ IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime
      F ⟨𝔓 i, hprime i, h0 i⟩,
        x ∈ (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F ⟨𝔓 i, hprime i, h0
          i⟩).nonunits →
        ∃ y ∈ IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F ⟨𝔓 i, hprime i, h0 i⟩, x
          = algebraMap O F ϖ * y) := by
  classical
  let S := ↥(integralClosure O F)
  let p := IsLocalRing.maximalIdeal O
  have hp : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field O
  have : Module.IsTorsionFree O S := ValuationSubring.DVR.isTorsionFree_integralClosure E
  let point (i : ι) : p.primesOver S := ⟨𝔓 i, hprime i, hover i⟩
  have hpoint : Function.Injective point := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  let weight (q : p.primesOver S) := q.val.ramificationIdx O * q.val.inertiaDeg O
  have htotal : ∑ q, weight q = Module.finrank E F := by
    calc
      _ = Module.finrank O S := Ideal.sum_ramification_inertia_eq_finrank p S
      _ = Module.finrank E F := (IsFractionRing.finrank_eq O E S F).symm
  have hindex (q : p.primesOver S) : 0 < q.val.ramificationIdx O := by
    have : q.val.IsPrime := q.property.1
    have : q.val.LiesOver p := q.property.2
    exact Ideal.ramificationIdx_pos_of_isDedekindDomain' q.val hp
  have hdegree (q : p.primesOver S) : 0 < q.val.inertiaDeg O := by
    have : q.val.IsPrime := q.property.1
    exact Ideal.inertiaDeg_pos q.val O
  have hinertia (i : ι) : (𝔓 i).inertiaDeg O ≤ weight (point i) :=
    Nat.le_mul_of_pos_left _ (hindex (point i))
  have hweight (i : ι) : d i ≤ weight (point i) := (hd i).trans (hinertia i)
  let listed : Finset (p.primesOver S) := Finset.univ.image point
  have hsumListed : ∑ q ∈ listed, weight q = ∑ i, weight (point i) :=
    Finset.sum_image (fun _ _ _ _ h ↦ hpoint h)
  have hlower : ∑ i, d i ≤ ∑ q ∈ listed, weight q := by
    rw [hsumListed]
    exact Finset.sum_le_sum fun i _ ↦ hweight i
  have hsumParts := Finset.sum_add_sum_compl listed weight
  rw [htotal] at hsumParts
  have hused : (∑ q ∈ listed, weight q) = Module.finrank E F :=
    le_antisymm (Nat.le.intro hsumParts) (hsum.trans hlower)
  have hremaining : ∑ q ∈ listedᶜ, weight q = 0 := by
    apply Nat.add_left_cancel
    rw [Nat.add_zero, hsumParts, hused]
  have hsurj : Function.Surjective point := by
    intro q
    by_contra h
    have hq : q ∈ listedᶜ :=
      Finset.mem_compl.mpr fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        exact h ⟨i, hi⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hremaining q hq
    exact (Nat.mul_pos (hindex q) (hdegree q)).ne' hz
  have hsumExact : ∑ i, d i = Module.finrank E F :=
    le_antisymm (hlower.trans_eq hused) hsum
  have hterm (i : ι) : d i = weight (point i) := by
    have heq : ∑ i, d i = ∑ i, weight (point i) :=
      hsumExact.trans (hsumListed.symm.trans hused).symm
    exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hweight i)).mp heq i (Finset.mem_univ i)
  have hf (i : ι) : (𝔓 i).inertiaDeg O = d i :=
    le_antisymm ((hinertia i).trans (hterm i).ge) (hd i)
  have he (i : ι) : (𝔓 i).ramificationIdx O = 1 := by
    apply Nat.eq_of_mul_eq_mul_right (hdegree (point i))
    change weight (point i) = 1 * (𝔓 i).inertiaDeg O
    rw [← hterm i, hf i, one_mul]
  have hrange : p.primesOver S = Set.range 𝔓 := by
    ext P
    constructor
    · intro hP
      obtain ⟨i, hi⟩ := hsurj ⟨P, hP⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (point i).property
  refine ⟨hrange, he, hf, hsumExact, ?_, ?_⟩
  · intro V hV hOV hn
    let center := ValuationSubring.DVR.center V hOV
    have hcenter : center ∈ p.primesOver S :=
      ⟨ValuationSubring.DVR.center_isPrime V hOV,
        ValuationSubring.DVR.center_liesOver V (ValuationSubring.DVR.Over.of_nonunits V hOV hn)⟩
    rw [hrange] at hcenter
    obtain ⟨i, hi⟩ := hcenter
    exact ⟨i, (ValuationSubring.DVR.valuationSubringAtPrime_eq_of_center V hOV hV
      ⟨𝔓 i, hprime i, h0 i⟩ hi).symm⟩
  · intro i ϖ hϖ x hx hxn
    let v : HeightOneSpectrum S := ⟨𝔓 i, hprime i, h0 i⟩
    let W := v.valuationSubringAtPrime F
    let hW := ValuationSubring.DVR.over_valuationSubringAtPrime v
    let : Algebra O W := ValuationSubring.DVR.overAlgebra W hW.mem
    have : IsScalarTower O S W := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    have : IsLocalization.AtPrime W (𝔓 i) := by
      change IsLocalization v.asIdeal.primeCompl ↥(v.valuationSubringAtPrime F)
      exact Localization.subalgebra.isLocalization_ofField F v.asIdeal.primeCompl
        v.asIdeal.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing W :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S (h0 i) W
    have hinjOW : Function.Injective (algebraMap O W) :=
      fun _ _ h ↦ (FaithfulSMul.algebraMap_injective O F) (congrArg ((↑) : W → F) h)
    have : FaithfulSMul O W := (faithfulSMul_iff_algebraMap_injective O W).mpr hinjOW
    have hindexBase : (IsLocalRing.maximalIdeal W).ramificationIdx O = 1 :=
      (IsLocalization.AtPrime.ramificationIdx_maximalIdeal O (𝔓 i)
        (IsDiscreteValuationRing.not_a_field W)).trans (he i)
    have hϖW : IsDiscreteValuationRing.addVal W (algebraMap O W ϖ) = 1 := by
      rw [Stacks.DiscreteValuationRing.Ramification.addVal_algebraMap_eq_ramificationIdx O W ϖ hϖ,
        Stacks.DiscreteValuationRing.Ramification.ramificationIdx_def,
        hindexBase]
      rfl
    let z : W := ⟨x, hx⟩
    have hxmax : z ∈ IsLocalRing.maximalIdeal W := W.coe_mem_nonunits_iff.mp hxn
    have hval : 1 ≤ IsDiscreteValuationRing.addVal W z :=
      Order.one_le_iff_ne_zero.mpr fun hz ↦ (IsLocalRing.mem_maximalIdeal z).mp hxmax
        (IsDiscreteValuationRing.addVal_eq_zero_iff.mp hz)
    rw [← hϖW, IsDiscreteValuationRing.addVal_le_iff_dvd] at hval
    obtain ⟨y, hy⟩ := hval
    exact ⟨(y : F), y.property, congrArg ((↑) : W → F) hy⟩

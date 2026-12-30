/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Batteries.Tactic.Init
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Nonunits
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring.RingNF
import Mathlib.Data.ENat.Monoid
import Mathlib.RingTheory.Localization.AsSubring
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.DVRValuationSubringEqSubMemNonunits
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import StacksFrontier.RingTheory.DiscreteValuationRing.ExtensionLevel.GaloisTotallyRamified

/-!
# exists Unique valuation Subring of pow eq mul
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs.existsUnique_valuationSubring_of_pow_eq_mul

open IsLocalRing Module

/-- A uniformizer-power equation of bounded degree forces total ramification. -/
theorem integralClosure_existsUnique_primesOver_of_pow_eq_mul
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra R L] [IsScalarTower R K L]
    (n : ℕ) (hn0 : 0 < n) (hn : finrank K L ≤ n)
    (π : R) (hπ : Irreducible π) (u v : L) (huv : u * v = 1) (hu : IsIntegral R u) (hv : IsIntegral
      R v)
    (ϖ : L) (hϖ : ϖ ^ n = algebraMap R L π * u) :
    finrank K L = n ∧
    ∃ P : Ideal ↥(integralClosure R L), P.IsMaximal ∧
      (maximalIdeal R).primesOver ↥(integralClosure R L) = {P} ∧
      P.ramificationIdx R = n ∧
      P.inertiaDeg R = 1 := by
  let S := integralClosure R L
  let p := IsLocalRing.maximalIdeal R
  have hu0 : u ≠ 0 := fun h => by
    rw [h, zero_mul] at huv
    exact zero_ne_one huv
  have huinv : IsIntegral R u⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right huv]
    exact hv
  have hdiv (P : Ideal S) (hP : P.IsMaximal) (hOver : P.LiesOver p) :
      n ∣ P.ramificationIdx R :=
    Stacks.DegreePExtensionLevel.GaloisTotallyRamified.dvd_ramificationIdx_of_pow_eq
      R K L n 1 ((Nat.coprime_one_right_iff n).2 trivial) π hπ ϖ u hu huinv hu0
      (by simpa only [pow_one] using hϖ) P hP (hOver := hOver)
  obtain ⟨P, hP, hOver, hUnique, hf⟩ :=
    Stacks.DiscreteValuationRing.EppLevelInduction.isTotallyRamified_of_dvd_ramificationIdx
      R K L n hn0 hn hdiv
  have he : P.ramificationIdx R = finrank K L :=
    IsDiscreteValuationRing.ramificationIdx_eq_finrank_of_totallyRamified
      R K L ⟨P, hP, hOver, hUnique, hf⟩ P hP hOver
  have hdegree : finrank K L = n := by
    have hdvd := hdiv P hP hOver
    rw [he] at hdvd
    exact hn.antisymm (Nat.le_of_dvd Module.finrank_pos hdvd)
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2
    (ValuationSubring.DVR.algebraMap_integralClosure_injective K)
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  refine ⟨hdegree, P, hP, ?_, he.trans hdegree, hf⟩
  ext Q
  constructor
  · intro hQ
    have : Q.LiesOver p := hQ.2
    exact Set.mem_singleton_iff.mpr
      (hUnique Q (hQ.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q)) hQ.2)
  · rintro rfl
    exact ⟨hP.isPrime, hOver⟩

/-- The totally ramified valuation ring has the given root as a uniformizer. -/
theorem _root_.existsUnique_valuationSubring_of_pow_eq_mul
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra R L] [IsScalarTower R K L]
    (n : ℕ) (hn0 : 0 < n) (hn : finrank K L ≤ n)
    (π : R) (hπ : Irreducible π) (u v : L) (huv : u * v = 1) (hu : IsIntegral R u) (hv : IsIntegral
      R v)
    (ϖ : L) (hϖ : ϖ ^ n = algebraMap R L π * u) :
    finrank K L = n ∧
    ∃ (W : ValuationSubring L) (hRW : ∀ r : R, algebraMap R L r ∈ W),
      (∀ r ∈ maximalIdeal R, (⟨algebraMap R L r, hRW r⟩ : ↥W) ∈ maximalIdeal ↥W) ∧
      IsDiscreteValuationRing ↥W ∧
      (∃ hϖW : ϖ ∈ W, maximalIdeal ↥W = Ideal.span {(⟨ϖ, hϖW⟩ : ↥W)}) ∧
      (∀ w : ↥W, ∃ r : R, w - ⟨algebraMap R L r, hRW r⟩ ∈ maximalIdeal ↥W) ∧
      (∀ k : K, algebraMap K L k ∈ W ↔ ∃ r : R, algebraMap R K r = k) ∧
      (∀ (W' : ValuationSubring L) (hRW' : ∀ r : R, algebraMap R L r ∈ W'),
        (∀ r ∈ maximalIdeal R, (⟨algebraMap R L r, hRW' r⟩ : ↥W') ∈ maximalIdeal ↥W') → W' = W) :=
          by
  classical
  obtain ⟨hfin, P, hPmax, hPover, heP, hfP⟩ :=
    integralClosure_existsUnique_primesOver_of_pow_eq_mul R K L n hn0 hn π hπ u v huv hu hv ϖ hϖ
  let S := integralClosure R L
  let p := IsLocalRing.maximalIdeal R
  have : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  have : Module.Finite R S := IsIntegralClosure.finite R K L S
  have : Module.IsTorsionFree R S := ValuationSubring.DVR.isTorsionFree_integralClosure K
  have : IsFractionRing S L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  have : P.IsPrime := hPmax.isPrime
  have : P.LiesOver p :=
    (show P ∈ p.primesOver S from hPover.symm ▸ Set.mem_singleton P).2
  have hP0 : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) P
  let w : IsDedekindDomain.HeightOneSpectrum S := ⟨P, hPmax.isPrime, hP0⟩
  let W := w.valuationSubringAtPrime L
  have : IsLocalization.AtPrime W P :=
    Localization.subalgebra.isLocalization_ofField L w.asIdeal.primeCompl
      w.asIdeal.primeCompl_le_nonZeroDivisors
  have hDVR : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP0 W
  obtain ⟨hUnique, hRW, hNonunit, hres, ρ, b, hρ, hb⟩ :=
    IsDiscreteValuationRing.valuationSubring_eq_and_exists_sub_nonunit_of_unique_prime
      (O := R) L π hπ n P hP0 hPover heP hfP W rfl
  have hCenter (r : R) (hr : r ∈ maximalIdeal R) :
      (⟨algebraMap R L r, hRW r⟩ : W) ∈ maximalIdeal W :=
    W.coe_mem_nonunits_iff.mp ((hNonunit r).2 hr)
  let B := (ValuationRing.valuation R K).valuationSubring
  let e : R ≃+* B := ValuationRing.equivInteger R K
  have hBase : ValuationSubring.DVR.Over ↥B W := by
    constructor
    · intro b
      obtain ⟨r, rfl⟩ := e.surjective b
      change algebraMap K L (algebraMap R K r) ∈ W
      rw [← IsScalarTower.algebraMap_apply R K L]
      exact hRW r
    · intro b
      obtain ⟨r, rfl⟩ := e.surjective b
      change algebraMap K L (algebraMap R K r) ∈ W.nonunits ↔ e r ∈ maximalIdeal B
      rw [← IsScalarTower.algebraMap_apply R K L, hNonunit]
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        mem_nonunits_iff, MulEquiv.isUnit_map e]
  have hComap := (ValuationSubring.DVR.over_iff_comap_eq B W).mp hBase
  have hRestrict (k : K) : algebraMap K L k ∈ W ↔ ∃ r : R, algebraMap R K r = k := by
    change k ∈ W.comap (algebraMap K L) ↔ _
    rw [hComap]
    exact ValuationRing.mem_integer_iff R K k
  let t : W := algebraMap S W
    ⟨ϖ, IsIntegral.of_pow hn0 (hϖ.symm ▸ isIntegral_algebraMap.mul hu)⟩
  let a : W := algebraMap S W ⟨u, hu⟩
  have ha : IsUnit a :=
    isUnit_iff_exists_inv.mpr ⟨algebraMap S W ⟨v, hv⟩, Subtype.ext huv⟩
  have hpow : t ^ n = (↑b * a) * ρ ^ n := by
    apply Subtype.ext
    change ϖ ^ n = (((b : W) : L) * u) * (ρ : L) ^ n
    rw [hϖ, hb, mul_right_comm]
  open IsDiscreteValuationRing in
  have ht : Irreducible t := by
    have hval : addVal W (t ^ n) = n := by
      rw [hpow, addVal_mul, addVal_eq_zero_iff.mpr (b.isUnit.mul ha), zero_add, hρ.addVal_pow]
    rw [addVal_pow, nsmul_eq_mul] at hval
    have hcount : n * (addVal W t).toNat = n := by
      simpa only [ENat.toNat_mul, ENat.toNat_natCast] using congrArg ENat.toNat hval
    have hone := Nat.eq_of_mul_eq_mul_left hn0 (hcount.trans (Nat.mul_one n).symm)
    have heq : addVal W t = addVal W ρ :=
      ((ENat.toNat_eq_iff Nat.one_ne_zero).mp hone).trans (addVal_uniformizer hρ).symm
    exact ((addVal_eq_iff_associated t ρ).mp heq).symm.irreducible hρ
  refine ⟨hfin, W, hRW, hCenter, hDVR, ⟨t.property, ht.maximalIdeal_eq⟩, ?_, hRestrict, ?_⟩
  · intro x
    obtain ⟨r, hr⟩ := hres x
    exact ⟨r, W.coe_mem_nonunits_iff.mp hr⟩
  · intro V hRV hV
    exact hUnique V W hRV (fun r hr ↦ V.coe_mem_nonunits_iff.mpr (hV r hr))
      hRW (fun r hr ↦ (hNonunit r).2 hr)

end AlgebraicCurves.Valuations.Proofs.existsUnique_valuationSubring_of_pow_eq_mul
end ProofImplementation

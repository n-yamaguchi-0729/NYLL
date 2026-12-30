/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.DeepPrincipalPowers
public import Nyll.JannsenWingberg.Arithmetic.PadicResidueCharacteristic
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # The native ideal and normalized valuation ramification indices over the p-adics -/

public section

namespace LocalFieldTheory

open DiscreteValuationField.LocalField DiscreteValuationField.Examples.Qp
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

private theorem maximalIdeal_nativePadic_eq_span_prime :
    (𝓂[ℚ_[p]] : Ideal 𝒪[ℚ_[p]]) = Ideal.span {(p : 𝒪[ℚ_[p]])} := by
  let v := padicDVRValuation p
  let w := ValuativeRel.valuation ℚ_[p]
  have h := (Valuation.isEquiv_iff_valuationSubring v w).mp
    (padicDVRValuation_isEquiv_valuativeRelValuation p)
  let e : ℤ_[p] ≃+* 𝒪[ℚ_[p]] := (padicIntEquivValuationSubring p).trans
    (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h))
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, PadicInt.maximalIdeal_eq_span_p,
    Ideal.map_span, Set.image_singleton, map_natCast]

variable (F : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra ℚ_[p] F]
  [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation F)]

omit [CharZero F] in
/-- Normalizing the discrete valuation on a p-adic extension preserves the
original residue characteristic. -/
theorem residueCharacteristic_localIntegerValuation_padicExtension :
    (ofWithZeroValuation (localIntegerValuation F)).residueCharacteristic = p := by
  let : CharP 𝓀[F] p := charP_residue_of_padicValuationExtension p F
  let e : IsLocalRing.ResidueField (localIntegerValuation F).valuationSubring ≃+* 𝓀[F] :=
    IsLocalRing.ResidueField.mapEquiv (localIntegerValuationSubringEquiv F)
  have h := e.toRingHom.charP e.injective p
  exact (ringChar.eq_iff (R := IsLocalRing.ResidueField
    (localIntegerValuation F).valuationSubring)).mpr h

private theorem span_padicPrime_eq_maximalIdeal_pow_normalized :
    Ideal.span {(p : 𝒪[F])} =
      (𝓂[F] : Ideal 𝒪[F]) ^ ramificationIndexOfWithZeroValuation (localIntegerValuation F) := by
  have h := span_residueCharacteristic_eq_maximalIdeal_pow_ramificationIndex F
  change Ideal.span {(((ofWithZeroValuation (localIntegerValuation F)).residueCharacteristic :
      ℕ) : 𝒪[F])} = _ at h
  rw [residueCharacteristic_localIntegerValuation_padicExtension p F] at h
  exact h

/-- The actual relative ideal ramification index over the p-adic field equals the
absolute index computed from the normalized valuation of the residue prime. -/
theorem ramificationIdx_padic_eq_ramificationIndex :
    (𝓂[F] : Ideal 𝒪[F]).ramificationIdx 𝒪[ℚ_[p]] =
      ramificationIndexOfWithZeroValuation (localIntegerValuation F) := by
  let R := 𝒪[ℚ_[p]]
  let S := 𝒪[F]
  let m : Ideal R := 𝓂[ℚ_[p]]
  let M : Ideal S := 𝓂[F]
  let e := ramificationIndexOfWithZeroValuation (localIntegerValuation F)
  let f := algebraMap R S
  have hMap : m.map f = Ideal.span {(p : S)} := by
    change (𝓂[ℚ_[p]] : Ideal R).map f = _
    rw [maximalIdeal_nativePadic_eq_span_prime p, Ideal.map_span, Set.image_singleton, map_natCast]
  have hPow : m.map f = M ^ e := hMap.trans (span_padicPrime_eq_maximalIdeal_pow_normalized p F)
  have hNonzero : m.map f ≠ ⊥ := by
    intro h
    have hp0 := Ideal.span_singleton_eq_bot.mp (hMap.symm.trans h)
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hp0
  let : M.LiesOver m :=
    ⟨(ValuationTheory.DiscreteValuationField.ResidueField.comap_maximalIdeal_eq f).symm⟩
  have hM : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField
    (IsLocalRing.maximalIdeal.isMaximal S) (IsDiscreteValuationRing.not_isField S)
  have hprime := Ideal.prime_of_isPrime hM (by infer_instance)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count m M hNonzero, hPow,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible,
    normalize_eq, Multiset.nsmul_singleton, Multiset.count_replicate_self]

/-- The residue prime belongs to the maximal ideal raised to the native ramification index. -/
theorem natCast_mem_maximalIdeal_pow_padicRamificationIdx :
    (p : 𝒪[F]) ∈ (𝓂[F] : Ideal 𝒪[F]) ^ (𝓂[F] : Ideal 𝒪[F]).ramificationIdx 𝒪[ℚ_[p]] := by
  rw [ramificationIdx_padic_eq_ramificationIndex p F,
    ← span_padicPrime_eq_maximalIdeal_pow_normalized p F]
  exact Ideal.subset_span (Set.mem_singleton _)

end LocalFieldTheory

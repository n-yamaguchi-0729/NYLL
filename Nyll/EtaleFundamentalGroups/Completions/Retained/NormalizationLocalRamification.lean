/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Nyll.EtaleFundamentalGroups.Completions.Retained.Component.LocalizationFractionRing
public import Nyll.EtaleFundamentalGroups.LocalGeometry.DVR.FiniteToStandardDVF
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.FieldLocalization
public import Nyll.EtaleFundamentalGroups.Normalization.Primes.AtLargerPrime
import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport

/-!
# Ramification in the normalization of a retained completed component

Let `N ≤ Q` be the generic/branch part of a retained completed tensor-prime
chain.  The localization at `Q` is assumed to have already been
source-produced as a DVR.  Its fraction field is the literal tensor
component selected by `N`, by
`retainedCompletedChosenComponentLocalization_isFractionRing`.

If `qhat` is a prime of the normalization of that same component lying over
`Q`, its local ring has the same fraction field.  The canonical local map
from the DVR at `Q` to the normalization local ring is an isomorphism: in a
valuation ring every fraction, or its inverse, is integral, and locality of
the map rules out the inverse-only case.  Thus the normalization step has
vertical ramification index one, and the ramification index over the
completed base is unchanged.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups

universe uR uR' uS uK uL uK'

private theorem maximalIdeal_ramificationIdx_eq_of_algEquiv
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [IsLocalRing B] [IsLocalRing C]
    (e : B ≃ₐ[A] C) :
    (IsLocalRing.maximalIdeal B).ramificationIdx A =
      (IsLocalRing.maximalIdeal C).ramificationIdx A := by
  have hram := Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx_map
    (RingEquiv.refl A) e.toRingEquiv (fun x ↦ (e.commutes x).symm)
    (IsLocalRing.maximalIdeal B)
  erw [IsLocalRing.map_ringEquiv_maximalIdeal] at hram
  exact hram

private theorem localRamification {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver P] :
    let : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
      Localization.AtPrime.algebraOfLiesOver P Q
    (IsLocalRing.maximalIdeal (Localization.AtPrime Q)).ramificationIdx
      (Localization.AtPrime P) = Q.ramificationIdx A := by
  intro alg
  have h := ramificationIdx_map_eq_of_isLocalization
    (R := A) (S := B) (R' := Localization.AtPrime P) (S' := Localization.AtPrime Q)
    P.primeCompl Q.primeCompl Q (Set.disjoint_compl_left_iff_subset.mpr le_rfl)
  rw [Localization.AtPrime.map_eq_maximalIdeal] at h
  exact h

private def localFractionEquiv (W D Ω : Type*) [CommRing W] [IsDomain W]
    [ValuationRing W] [CommRing D] [Field Ω] [Algebra W D] [Algebra W Ω] [Algebra D Ω]
    [IsFractionRing W Ω] [IsFractionRing D Ω] [IsScalarTower W D Ω]
    [IsLocalHom (algebraMap W D)] : W ≃ₐ[W] D := by
  have hTowerHom := (IsScalarTower.algebraMap_eq W D Ω).symm
  have hWDInjective : Function.Injective (algebraMap W D) := by
    intro x y hxy
    apply IsFractionRing.injective W Ω
    rw [← hTowerHom]
    exact congrArg (algebraMap D Ω) hxy
  have hWDSurjective : Function.Surjective (algebraMap W D) := by
    intro d
    by_cases hd : d = 0
    · refine ⟨0, ?_⟩
      rw [map_zero, hd]
    let x : Ω := algebraMap D Ω d
    have hx : x ≠ 0 := by
      exact (map_ne_zero_iff _ (IsFractionRing.injective D Ω)).2 hd
    obtain ⟨w, hw⟩ | ⟨w, hw⟩ :=
      ValuationRing.isInteger_or_isInteger (R := W) x
    · refine ⟨w, ?_⟩
      apply IsFractionRing.injective D Ω
      simpa only [IsScalarTower.algebraMap_apply W D Ω] using hw
    · have hprodΩ :
          algebraMap D Ω (algebraMap W D w * d) =
            algebraMap D Ω 1 := by
        rw [map_mul, map_one,
          ← IsScalarTower.algebraMap_apply W D Ω, hw]
        exact inv_mul_cancel₀ hx
      have hprodD : algebraMap W D w * d = 1 :=
        (IsFractionRing.injective D Ω) hprodΩ
      have hunitMap : IsUnit (algebraMap W D w) := by
        rw [isUnit_iff_exists_inv]
        exact ⟨d, hprodD⟩
      have hunitW : IsUnit w :=
        (isUnit_map_iff (algebraMap W D) w).mp hunitMap
      rcases hunitW with ⟨u, rfl⟩
      refine ⟨↑u⁻¹, ?_⟩
      calc
        algebraMap W D (↑u⁻¹) =
            algebraMap W D (↑u⁻¹) * 1 := (mul_one _).symm
        _ = algebraMap W D (↑u⁻¹) *
              (algebraMap W D (↑u) * d) := by rw [hprodD]
        _ = d := by
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact AlgEquiv.ofBijective (Algebra.ofId W D) ⟨hWDInjective, hWDSurjective⟩

variable {R : Type uR} {R' : Type uR'} {S : Type uS}
variable [CommRing R] [IsDomain R]
variable [CommRing R'] [IsDomain R'] [Algebra R R']
variable [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
variable {K' : Type uK'} [Field K'] [Algebra R' K']
variable [IsFractionRing R' K']
variable {K : Type uK} {L : Type uL}
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra S L] [IsFractionRing S L]
variable [Algebra R L] [IsScalarTower R S L]
variable [Algebra K L] [IsScalarTower R K L]
variable [Algebra R K'] [IsScalarTower R R' K']
variable [Algebra K K'] [IsScalarTower R K K']

/-- The local ring of the normalization of the retained component is the
same DVR as the retained tensor localization, and hence has exactly the
same ramification index over the completed base.

The local algebra equivalence is returned together with the numerical
equality.  Its fraction-field comparison, injectivity, and surjectivity are
all constructed internally; no kernel, fraction equivalence, or vertical
ramification equality is an input. -/
theorem
    retainedCompletedNormalizationAtPrime_localAlgEquiv_and_ramificationIdx_eq
    (N Q : Ideal (R' ⊗[R] S)) [N.IsPrime]
    [N.LiesOver (⊥ : Ideal R')] [Q.IsPrime] (hNQ : N ≤ Q)
    [IsDomain (Localization.AtPrime Q)]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] :
    let T := R' ⊗[R] S
    let m := retainedCompletedGenericTensorIdeal
      (R := R) (R' := R') (S := S) (K := K) (L := L)
      (K' := K') N
    letI : m.IsMaximal := retainedCompletedGenericTensorIdeal_isMaximal
      (R := R) (R' := R') (S := S) (K := K) (L := L)
      (K' := K') N
    let Omega := GenericTensorFieldComponent m
    let r'OmegaAlgebra : Algebra R' Omega :=
      genericTensorFieldComponentLeftScalarAlgebra (R := R') m
    letI : Algebra R' Omega := r'OmegaAlgebra
    letI : SMul R' Omega := r'OmegaAlgebra.toSMul
    letI : IsScalarTower R' K' Omega :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let IC := integralClosure R' Omega
    let jIC := retainedCompletedChosenNormalizationAlgHom
      (R := R) (R' := R') (S := S) (K := K) (L := L)
      (K' := K') N
    letI : Algebra T IC := jIC.toAlgebra
    letI : IsScalarTower R' T IC :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (jIC.commutes x).symm
    ∀ (qhat : Ideal IC) [qhat.IsPrime] [qhat.LiesOver Q],
      let P := Q.under R'
      letI : P.IsPrime := inferInstance
      letI : Q.LiesOver P := Ideal.over_under (A := R') Q
      letI : qhat.LiesOver P := Ideal.LiesOver.trans qhat Q P
      let V := Localization.AtPrime P
      let W := Localization.AtPrime Q
      let D := Localization.AtPrime qhat
      letI : Algebra V W :=
        Localization.AtPrime.algebraOfLiesOver P Q
      letI : Algebra V D :=
        Localization.AtPrime.algebraOfLiesOver P qhat
      ∃ _ : W ≃ₐ[V] D,
        qhat.ramificationIdx R' = Q.ramificationIdx R' := by
  classical
  intro T m Omega r'OmegaAlgebra IC jIC qhat primeQhat liesQhat P V W D
  let : m.IsMaximal := retainedCompletedGenericTensorIdeal_isMaximal
    (R := R) (R' := R') (S := S) (K := K) (L := L) (K' := K') N
  let : Algebra R' Omega := r'OmegaAlgebra
  let : SMul R' Omega := r'OmegaAlgebra.toSMul
  let : IsScalarTower R' K' Omega := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra T IC := jIC.toAlgebra
  let : IsScalarTower R' T IC := IsScalarTower.of_algebraMap_eq fun x => (jIC.commutes x).symm
  let : P.IsPrime := inferInstance
  let : Q.LiesOver P := Ideal.over_under (A := R') Q
  let : qhat.LiesOver P := Ideal.LiesOver.trans qhat Q P
  let : Algebra V W := Localization.AtPrime.algebraOfLiesOver P Q
  let : Algebra V D := Localization.AtPrime.algebraOfLiesOver P qhat
  let j := retainedCompletedChosenComponentAlgHom
    (R := R) (R' := R') (S := S) (K := K) (L := L)
    (K' := K') N
  let : Algebra T Omega := j.toAlgebra
  let : Algebra IC D := inferInstanceAs (Algebra IC (Localization.AtPrime qhat))
  let : SMul IC D := (inferInstance : Algebra IC D).toSMul
  let : Algebra W D :=
    Localization.AtPrime.algebraOfLiesOver Q qhat
  let : IsLocalHom (algebraMap W D) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom
      Q qhat (algebraMap T IC) Ideal.LiesOver.over
  let : Algebra W Omega :=
    retainedCompletedChosenComponentLocalizationAlgebra
      (R := R) (R' := R') (S := S) (K := K) (L := L)
      (K' := K') N Q hNQ
  let : IsScalarTower T W Omega :=
    retainedCompletedChosenComponentLocalization_isScalarTower
      (R := R) (R' := R') (S := S) (K := K) (L := L)
      (K' := K') N Q hNQ
  let : IsFractionRing W Omega :=
    retainedCompletedChosenComponentLocalization_isFractionRing
      (R := R) (R' := R') (S := S) (K := K) (L := L)
      (K' := K') N Q hNQ
  let : FiniteDimensional K L :=
    fractionFields_finiteDimensional_of_moduleFinite
      (V := R) (W := S) (K := K) (L := L)
  let : IsScalarTower R' K' Omega := inferInstance
  let : IsFractionRing IC Omega :=
    IsIntegralClosure.isFractionRing_of_finite_extension R' K' Omega IC
  let : Algebra D Omega :=
    localizationAtPrimeToFractionFieldAlgebra (K := Omega) qhat
  let : IsScalarTower IC D Omega :=
    localizationAtPrimeToFractionField_isScalarTower
      (K := Omega) qhat
  let : IsFractionRing D Omega :=
    localizationAtPrimeToFractionField_isFractionRing
      (K := Omega) qhat
  let : IsScalarTower T IC Omega :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower T IC D := inferInstance
  let : IsScalarTower T D Omega := IsScalarTower.to₁₃₄ T IC D Omega
  let : IsScalarTower T W D := inferInstance
  let : IsScalarTower W D Omega := by
    apply IsScalarTower.of_algebraMap_eq'
    apply IsLocalization.ringHom_ext Q.primeCompl
    erw [← IsScalarTower.algebraMap_eq T W Omega,
      RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq T W D,
      ← IsScalarTower.algebraMap_eq T D Omega]
  let eW := localFractionEquiv W D Omega
  let eV : W ≃ₐ[V] D := eW.restrictScalars V
  exact ⟨eV, (localRamification P qhat).symm.trans
    ((maximalIdeal_ramificationIdx_eq_of_algEquiv eV).symm.trans (localRamification P Q))⟩

end EtaleFundamentalGroups

end

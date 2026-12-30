/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Nyll.SchemeTheory.RingTheory.Localization.InertiaDegree
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex

/-! # Valuation rings over a discrete valuation ring with a single prime above it -/

@[expose] public section

open IsDedekindDomain (HeightOneSpectrum)
open IsLocalRing

namespace IsDiscreteValuationRing

/-- A sole prime on the normalization determines the valuation ring, its residue lifts, and
the expression of the base uniformizer in terms of the localized uniformizer. -/
theorem valuationSubring_eq_and_exists_sub_nonunit_of_unique_prime
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (E : Type*) [Field E] [Algebra O E]
    [IsDedekindDomain ↥(integralClosure O E)] [Module.Finite O ↥(integralClosure O E)]
    [IsFractionRing ↥(integralClosure O E) E]
    (ϖ : O) (hϖ : Irreducible ϖ) (n : ℕ)
    (𝔓 : Ideal ↥(integralClosure O E)) [h𝔓 : 𝔓.IsPrime] (h0 : 𝔓 ≠ ⊥)
    (hover : (IsLocalRing.maximalIdeal O).primesOver ↥(integralClosure O E) = {𝔓})
    (he : 𝔓.ramificationIdx O = n)
    (hf : 𝔓.inertiaDeg O = 1)
    (W : ValuationSubring E)
    (hW : W = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime E ⟨𝔓, h𝔓, h0⟩) :
    (∀ W₁ W₂ : ValuationSubring E,
        (∀ x : O, algebraMap O E x ∈ W₁) → (∀ x ∈ IsLocalRing.maximalIdeal O, algebraMap O E x ∈
          W₁.nonunits) →
        (∀ x : O, algebraMap O E x ∈ W₂) → (∀ x ∈ IsLocalRing.maximalIdeal O, algebraMap O E x ∈
          W₂.nonunits) →
        W₁ = W₂) ∧
    (∀ x : O, algebraMap O E x ∈ W) ∧
    (∀ x : O, algebraMap O E x ∈ W.nonunits ↔ x ∈ IsLocalRing.maximalIdeal O) ∧
    (∀ e : ↥W, ∃ f : O, (e : E) - algebraMap O E f ∈ W.nonunits) ∧
    (∃ (π : ↥W) (v : (↥W)ˣ), Irreducible π ∧
      algebraMap O E ϖ = ((v : ↥W) : E) * ((π : ↥W) : E) ^ n) := by
  let S := ↥(integralClosure O E)
  let p := IsLocalRing.maximalIdeal O
  let P : HeightOneSpectrum S := ⟨𝔓, h𝔓, h0⟩
  subst W
  let T := P.valuationSubringAtPrime E
  have hOS : Function.Injective (algebraMap O S) := by
    let f := algebraMap O S
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hk
    have hmax := Ring.DimensionLEOne.maximalOfPrime hk (RingHom.ker_isPrime f)
    have hfield := (Ideal.Quotient.maximal_ideal_iff_isField_quotient (RingHom.ker f)).mp hmax
    let : Algebra (O ⧸ RingHom.ker f) S := f.kerLift.toAlgebra
    have hf : f.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
    have : Algebra.IsIntegral (O ⧸ RingHom.ker f) S :=
      algebraMap_isIntegral_iff.mp hf.kerLift
    let : Field S := (isField_of_isIntegral_of_isField' hfield).toField
    exact h0 ((Ideal.eq_bot_or_top 𝔓).resolve_right h𝔓.ne_top)
  have hOE : Function.Injective (algebraMap O E) :=
    (IsFractionRing.injective S E).comp hOS
  have : FaithfulSMul O E := (faithfulSMul_iff_algebraMap_injective O E).2 hOE
  let K := FractionRing O
  let : Algebra K E := FractionRing.liftAlgebra O E
  have : IsScalarTower O K E := FractionRing.isScalarTower_liftAlgebra O E
  have hT : ValuationSubring.DVR.Over O T :=
    ValuationSubring.DVR.over_valuationSubringAtPrime P
  have hunique (A B : ValuationSubring E) (hA : ValuationSubring.DVR.Over O A)
      (hB : ValuationSubring.DVR.Over O B) : A = B := by
    have center_eq (V : ValuationSubring E) (hV : ValuationSubring.DVR.Over O V) :
        ValuationSubring.DVR.center V hV.mem = 𝔓 := by
      have hv : ValuationSubring.DVR.center V hV.mem ∈ p.primesOver S :=
        ⟨ValuationSubring.DVR.center_isPrime V hV.mem,
          ValuationSubring.DVR.center_liesOver V hV⟩
      rw [show p.primesOver S = {𝔓} from hover] at hv
      exact Set.mem_singleton_iff.mp hv
    exact (ValuationSubring.DVR.eq_iff_center_eq K A B hA hB).2
      ((center_eq A hA).trans (center_eq B hB).symm)
  let : Algebra O T := ValuationSubring.DVR.overAlgebra T hT.mem
  have : IsScalarTower O S T := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : 𝔓.IsMaximal := h𝔓.isMaximal h0
  have : IsLocalization.AtPrime T 𝔓 := by
    change IsLocalization P.asIdeal.primeCompl ↥(P.valuationSubringAtPrime E)
    exact Localization.subalgebra.isLocalization_ofField E P.asIdeal.primeCompl
      P.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing T :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S h0 T
  have : IsLocalHom (algebraMap O T) := by
    refine ⟨fun a ha ↦ (IsLocalRing.notMem_maximalIdeal.mp fun hn ↦ ?_)⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 (T.coe_mem_nonunits_iff.1 ((hT.nonunit_iff a).2 hn))
      ha
  let m := IsLocalRing.maximalIdeal T
  have : m.LiesOver 𝔓 :=
    ⟨(IsLocalization.AtPrime.under_maximalIdeal T 𝔓).symm⟩
  have hfT : m.inertiaDeg O = 1 := by
    rw [Ideal.inertiaDeg_tower (R := O) 𝔓 m, hf,
      IsLocalization.AtPrime.inertiaDeg_maximalIdeal_eq_one 𝔓 T, one_mul]
  refine ⟨fun A B hA hnA hB hnB ↦
    hunique A B (ValuationSubring.DVR.Over.of_nonunits A hA hnA)
      (ValuationSubring.DVR.Over.of_nonunits B hB hnB),
    hT.mem, hT.nonunit_iff, ?_, ?_⟩
  · have hdim : Module.finrank (ResidueField O) (ResidueField T) = 1 :=
      (Ideal.inertiaDeg_eq_of_isMaximal p m).symm.trans hfT
    have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim).surjective
    intro e
    obtain ⟨r, hr⟩ := hsurj (residue T e)
    obtain ⟨a, rfl⟩ := residue_surjective r
    refine ⟨a, ?_⟩
    change ((e - algebraMap O T a : T) : E) ∈ T.nonunits
    rw [ValuationSubring.coe_mem_nonunits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero,
      ← ResidueField.algebraMap_residue]
    exact hr.symm
  · have hOT : Function.Injective (algebraMap O T) :=
      fun a b hab ↦ hOE (congrArg ((↑) : T → E) hab)
    have : FaithfulSMul O T := (faithfulSMul_iff_algebraMap_injective O T).mpr hOT
    have heT : m.ramificationIdx O = n :=
      (IsLocalization.AtPrime.ramificationIdx_maximalIdeal O 𝔓
        (IsDiscreteValuationRing.not_a_field T)).trans he
    obtain ⟨π, hπ⟩ := exists_irreducible T
    have hval : addVal T (algebraMap O T ϖ) = addVal T (π ^ n) := by
      rw [Stacks.DiscreteValuationRing.Ramification.addVal_algebraMap_eq_ramificationIdx O T ϖ hϖ,
        Stacks.DiscreteValuationRing.Ramification.ramificationIdx_def,
        show (IsLocalRing.maximalIdeal T).ramificationIdx O = n from heT, hπ.addVal_pow]
    obtain ⟨u, hu⟩ := (addVal_eq_iff_associated _ _).mp hval.symm
    refine ⟨π, u, hπ, ?_⟩
    change (algebraMap O T ϖ : E) = (u : T) * (π : E) ^ n
    rw [← hu, MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_comm]

end IsDiscreteValuationRing

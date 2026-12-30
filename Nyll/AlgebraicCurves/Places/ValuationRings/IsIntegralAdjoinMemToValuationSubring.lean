/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.IntegralCriterion
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.ResidueFunctionIntegral

/-! # Integrality detected by all places of a function field -/

@[expose] public section

namespace AlgebraicCurve

private theorem isIntegral_adjoin_of_forall_place_mem
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] (t z : F)
    (h : ∀ v : Place K F, t ∈ v.toValuationSubring → z ∈ v.toValuationSubring) :
    IsIntegral (Algebra.adjoin K ({t} : Set F)) z := by
  let R := Algebra.adjoin K ({t} : Set F)
  refine AlgebraicGeometry.isIntegralElem_of_forall_valuationSubring (algebraMap R F) fun V hV => ?_
  by_contra hn
  have htop : V ≠ ⊤ := fun he => hn (he ▸ ValuationSubring.mem_top z)
  have hK (a : K) : algebraMap K F a ∈ V :=
    hV ⟨algebraMap K R a, rfl⟩
  obtain ⟨v, rfl⟩ := Place.exists_of_valuationSubring_of_finiteDimensional x V hK htop
  exact hn (h v (hV ⟨⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩, rfl⟩))

theorem isIntegral_adjoin_of_forall_mem_toValuationSubring
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set F)) F]
    (t z : F) (h : ∀ v : Place K F, t ∈ v.toValuationSubring → z ∈ v.toValuationSubring) :
    IsIntegral (Algebra.adjoin K ({t} : Set F)) z :=
  isIntegral_adjoin_of_forall_place_mem x t z h

theorem isIntegral_adjoin_of_forall_ord_nonneg
    {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero K] (t : F)
    (_ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    [HasPrincipalDivisors K F] (z : F)
    (hz : ∀ v : Place K F, 0 ≤ v.ord t → 0 ≤ v.ord z) :
    IsIntegral (Algebra.adjoin K ({t} : Set F)) z :=
  isIntegral_adjoin_of_forall_place_mem t t z fun v ht =>
    v.mem_toValuationSubring_of_ord_nonneg (hz v (v.ord_nonneg_of_mem ht))

end AlgebraicCurve

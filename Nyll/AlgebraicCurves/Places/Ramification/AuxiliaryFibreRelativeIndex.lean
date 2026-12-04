/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.NcardAlgHomCompEqPreimageEqRamificationIndex
public import Nyll.AlgebraicCurves.Places.Ramification.NormalizationPlaceInertiaCardinality
public import Nyll.AlgebraicCurves.Places.ValuationRings.NormalizationPrimeContraction
public import Nyll.SchemeTheory.AbhyankarLemma.Geometry.AbhyankarInertiaCardinality

/-! # The remaining ramification index in the auxiliary fibre is one -/

@[expose] public section

noncomputable section

open AlgebraicCurve TameAbhyankar.SGA1
open AlgebraicCurves.Places.Proofs
open Place_ncard_algHom_comp_eq_preimage_eq_ramificationIndexAlong.AlgebraicCurve

namespace AlgebraicCurve.Place

attribute [local instance] instIsPrimeCenter instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  EtaleFundamentalGroups.Inertia.normalizationInertiaImageAction

/-- In an actual tame compositum whose auxiliary inertia order absorbs the
original order, the indicated top place has relative ramification index one. -/
theorem ramificationIndex_eq_one_of_tame_auxiliary_compositum
    {k F E : Type*} [Field k] [IsAlgClosed k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsCurveOver k F] [IsCurveOver k E] [FiniteDimensional F E] [IsGalois F E]
    (M N : IntermediateField F E) [Normal F M] [IsGalois F N]
    [Algebra k N] [IsScalarTower k F N] [IsScalarTower k N E] [IsCurveOver k N]
    [FiniteDimensional F N] [FiniteDimensional N E]
    (hsup : M ⊔ N = ⊤) (v : Place k F) (w : Place k E) (hw : w.restrict F = v) :
    let V := v.toValuationSubring
    let : Algebra V M := Algebra.ofSubsemiring v.toValuationSubring
    let : Algebra V N := Algebra.ofSubsemiring v.toValuationSubring
    let : Algebra V E := Algebra.ofSubsemiring v.toValuationSubring
    let : IsScalarTower V F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : IsScalarTower V F N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : IsScalarTower V F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : IsScalarTower V M E := IsScalarTower.of_algebraMap_eq fun a ↦
      IsScalarTower.algebraMap_apply F M E (algebraMap V F a)
    let : IsScalarTower V N E := IsScalarTower.of_algebraMap_eq fun a ↦
      IsScalarTower.algebraMap_apply F N E (algebraMap V F a)
    (∀ (Q : Ideal (integralClosure V E)), [Q.IsMaximal] → NormalizationInertia.IsTameAt M Q) →
    (∀ (Q : Ideal (integralClosure V E)), [Q.IsMaximal] → NormalizationInertia.IsTameAt N Q) →
    (∀ (Q : Ideal (integralClosure V E)), [Q.IsMaximal] →
      Nat.card ((normalizationLowerPrime (V := V) M Q).toAddSubgroup.inertia Gal(M/F)) ∣
        Nat.card ((normalizationLowerPrime (V := V) N Q).toAddSubgroup.inertia Gal(N/F))) →
    w.ramificationIndex N = 1 := by
  intro V hVM hVN hVE hVFM hVFN hVFE hVME hVNE hM hN hDiv
  have hwN : (w.restrict N).restrict F = v :=
    (SpecialisationCount.restrict_restrict (F' := N) w).trans hw
  let Q := (fiberCenter E v hw).asIdeal
  have : Q.IsMaximal := (fiberCenter E v hw).isMaximal
  have ht := normalizationInertia_card_eq_right_of_tame_absorption M N hsup hM hN hDiv Q
  have hQ : normalizationLowerPrime (V := V) N Q = (fiberCenter N v hwN).asIdeal :=
    normalizationLowerPrime_fiberCenter_eq N v w hw hwN
  have hIndex : w.ramificationIndex F = (w.restrict N).ramificationIndex F := by
    apply (natCard_fiberCenter_inertia_eq_ramificationIndex v w hw).symm.trans
    apply ht.trans
    rw [hQ]
    exact natCard_fiberCenter_inertia_eq_ramificationIndex v (w.restrict N) hwN
  have hTower := SpecialisationCount.ramificationIndex_tower (F := F) (F' := N) w
  apply Nat.eq_of_mul_eq_mul_right ((w.restrict N).ramificationIndex_pos (F := F))
  exact hTower.symm.trans (hIndex.trans (one_mul _).symm)

end AlgebraicCurve.Place

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.NcardAlgHomCompEqPreimageEqRamificationIndex
public import Nyll.AlgebraicCurves.Places.Ramification.NormalizationPlaceInertiaCardinality
public import Nyll.AlgebraicCurves.Places.ValuationRings.NormalizationPrimeContraction

/-! # The inertia order at an actual contracted normalization prime -/

@[expose] public section

noncomputable section

open AlgebraicCurve TameAbhyankar.SGA1
open AlgebraicCurves.Places.Proofs
open Place_ncard_algHom_comp_eq_preimage_eq_ramificationIndexAlong.AlgebraicCurve

namespace AlgebraicCurve.Place

attribute [local instance] EtaleFundamentalGroups.Inertia.normalizationInertiaImageAction

/-- Contracting the specified centre and computing its inertia order gives
exactly the original ramification index of the restricted place. -/
theorem natCard_normalizationLowerPrime_fiberCenter_inertia
    {k F E : Type*} [Field k] [IsAlgClosed k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsCurveOver k F] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (N : IntermediateField F E) [Algebra k N] [IsScalarTower k F N] [IsScalarTower k N E]
    [FiniteDimensional F N] [FiniteDimensional N E] [IsGalois F N] [IsCurveOver k N]
    (v : Place k F) (w : Place k E) (hw : w.restrict F = v) :
    let V := v.toValuationSubring
    let : Algebra V N := Algebra.ofSubsemiring v.toValuationSubring
    let : Algebra V E := Algebra.ofSubsemiring v.toValuationSubring
    let : IsScalarTower V N E := IsScalarTower.of_algebraMap_eq fun a ↦
      IsScalarTower.algebraMap_apply F N E (algebraMap V F a)
    Nat.card ((normalizationLowerPrime (V := V) N (fiberCenter E v hw).asIdeal).inertia Gal(N/F)) =
      (w.restrict N).ramificationIndex F := by
  intro V hVN hVE hVNE
  have hwN : (w.restrict N).restrict F = v :=
    (SpecialisationCount.restrict_restrict (F' := N) w).trans hw
  rw [normalizationLowerPrime_fiberCenter_eq N v w hw hwN]
  exact natCard_fiberCenter_inertia_eq_ramificationIndex v (w.restrict N) hwN

end AlgebraicCurve.Place

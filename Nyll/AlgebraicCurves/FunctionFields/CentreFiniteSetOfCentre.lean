/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Models.Charts.NotIsAffineProper
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveIffTranscendentalFiniteDimensional
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.IsPrincipalIdealRing
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Models.Points.SurjectiveEqGenericPointOrIsClosedSingleton
import Nyll.AlgebraicCurves.Places.Rational.Basic
import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq

/-! # Places centered at a closed point

A single nonzero element of the maximal ideal gives a nonunit in the stalk
image and bounds the possible centers by its finite set of zeros.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve

private theorem nonzero_germ_at_closed_point {C : Scheme.{u}} [IsIntegral C]
    (nonaffine : ¬ IsAffine C) (z : C) (hz : IsClosed ({z} : Set C)) :
    ∃ s ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z), s ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro bot
  have field := IsLocalRing.isField_iff_maximalIdeal_eq.mpr bot
  have generic :=
    AlgebraicCurves.Models.Proofs.CurveModelPointClassification.PointsL8.eq_genericPoint_of_isField
      z field
  obtain ⟨U, affine, mem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := C) (x := z) (U := ⊤) trivial
  have full : U = ⊤ := by
    apply top_unique
    intro y _
    have dense : closure ({z} : Set C) = Set.univ := generic.symm ▸ (genericPoint_spec C).def
    rw [hz.closure_eq] at dense
    exact (Set.singleton_subset_iff.mpr mem) (dense.symm ▸ Set.mem_univ y)
  rw [full] at affine
  have : IsAffine (⊤ : C.Opens) := affine
  exact nonaffine (IsAffine.of_isIso C.topIso.inv)

theorem exists_centre_and_finite_setOf_centre_of_isClosed_singleton
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c]
    (hK : letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra; IsCurveOver k C.functionField)
    (z : C) (hz : IsClosed ({z} : Set C)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    (∃ v : Place k C.functionField, (∀ s : C.presheaf.stalk z,
          v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) ≤ 1 ∧
          (s ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z) →
            v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) < 1))) ∧
      {v : Place k C.functionField | (∀ s : C.presheaf.stalk z,
          v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) ≤ 1 ∧
          (s ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z) →
            v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) < 1))}.Finite := by
  intro coeff
  have : IsCurveOver k C.functionField := hK
  have : Algebra.EssFiniteType k C.functionField := essFiniteType_functionField c
  obtain ⟨s, hs, nz⟩ :=
    nonzero_germ_at_closed_point (not_isAffine_of_isProper_of_isCurveOver k c hK) z hz
  let j := algebraMap (C.presheaf.stalk z) C.functionField
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have js : j s ≠ 0 := fun h => nz (inj (h.trans (map_zero j).symm))
  constructor
  · let e := RingEquiv.ofBijective j.rangeRestrict
      ⟨fun _ _ h => inj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
    have : IsLocalRing j.range :=
      IsLocalRing.of_surjective' j.rangeRestrict j.rangeRestrict_surjective
    have nonunit (r) (hr : r ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z)) : ¬ IsUnit (e r) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr
      exact fun h => hr ((e.symm_apply_apply r) ▸ h.map e.symm)
    have constants (a : k) : algebraMap k C.functionField a ∈ j.range :=
      ⟨_, (baseToFunctionField_apply_eq_algebraMap_stalk c z a).symm⟩
    obtain ⟨x, -, finite, -⟩ := IsCurveOver.exists_separating_transcendental (K := k)
      (F := C.functionField)
    obtain ⟨v, contains, reflects⟩ :=
      Place.exists_forall_mem_and_mem_nonunits_iff_not_isUnit_of_isLocalRing
        x j.range constants ⟨e s, fun h => js (congrArg Subtype.val h), nonunit s hs⟩
    refine ⟨v, fun r => ?_⟩
    have hr : j r ∈ v.toValuationSubring := contains _ (e r).property
    refine ⟨v.mem_iff_adicValuation_le_one.mp hr, fun hm => ?_⟩
    let y : v.toValuationSubring := ⟨j r, hr⟩
    exact (v.mem_maximalIdeal_iff_adicValuation_lt_one y).mp
      ((ValuationSubring.coe_mem_nonunits_iff (a := y)).mp ((reflects (e r)).mpr (nonunit r hm)))
  · refine (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := k) (j s)).subset ?_
    intro v hv zero
    exact ((hv s).2 hs).ne ((v.ord_eq_zero_iff_adicValuation_eq_one js).mp zero)

end AlgebraicCurve

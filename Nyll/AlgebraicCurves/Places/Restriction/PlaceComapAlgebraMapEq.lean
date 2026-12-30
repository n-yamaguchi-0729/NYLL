/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Degree.DegNeZeroFiniteDimensionalAdjoin
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq

/-!
# Lifting a place and its residue map

The residue degree upstairs is positive by multiplicativity and the fundamental
inequality. The residue map is forced by its values on constants.
-/

@[expose] public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.exists_place_comap_algebraMap_eq_of_finite
    (κ : Type) [Field κ] [IsAlgClosed κ]
    (Ω : Type) [Field Ω] [Algebra κ Ω] (V : Place κ Ω)
    (res : IsLocalRing.ResidueField ↥V.toValuationSubring →+* κ)
    (hr : ∀ c : κ, res (algebraMap κ (IsLocalRing.ResidueField ↥V.toValuationSubring) c) = c)
    (x : Ω) (hx : Transcendental κ x) [FiniteDimensional ↥(IntermediateField.adjoin κ ({x} : Set
      Ω)) Ω]
    (Ω₁ : Type) [Field Ω₁] [Algebra κ Ω₁] [Algebra Ω Ω₁] [IsScalarTower κ Ω Ω₁] [Module.Finite Ω
      Ω₁] :
    ∃ (V₁ : Place κ Ω₁) (res₁ : IsLocalRing.ResidueField ↥V₁.toValuationSubring →+* κ)
      (ιO : ↥V.toValuationSubring →+* ↥V₁.toValuationSubring),
      V₁.toValuationSubring.comap (algebraMap Ω Ω₁) = V.toValuationSubring ∧
      (∀ a : ↥V.toValuationSubring, ((ιO a : ↥V₁.toValuationSubring) : Ω₁) = algebraMap Ω Ω₁ (a :
        Ω)) ∧
      (∀ c : κ, res₁ (algebraMap κ (IsLocalRing.ResidueField ↥V₁.toValuationSubring) c) = c) ∧
      (∀ a : ↥V.toValuationSubring,
        res₁ (IsLocalRing.residue ↥V₁.toValuationSubring (ιO a)) = res (IsLocalRing.residue
          ↥V.toValuationSubring a)) := by
  obtain ⟨W, rfl⟩ := V.exists_restrict_eq (M := Ω₁)
  have positive : 0 < W.deg := by
    rw [← W.deg_restrict_mul_inertiaDeg (F := Ω)]
    exact Nat.mul_pos (Nat.pos_of_ne_zero
      (Place.deg_ne_zero_of_finiteDimensional_adjoin x hx _))
      (W.inertiaDeg_pos_of_finiteDimensional (F := Ω))
  let : Module.Finite κ W.ResidueField := FiniteDimensional.of_finrank_pos positive
  let e := W.residueConstants
  refine ⟨W, e.symm.toRingEquiv.toRingHom, W.restrictInclusion Ω, rfl, fun _ => rfl,
    fun c => e.symm_apply_apply c, ?_⟩
  intro a
  let b := IsLocalRing.residue _ a
  have fixed : b = algebraMap κ (W.restrict Ω).ResidueField (res b) :=
    res.injective (hr (res b)).symm
  rw [← W.restrictResidueMap_residue (F := Ω)]
  change e.symm (W.restrictResidueMap Ω b) = res b
  refine (congrArg (fun z => e.symm (W.restrictResidueMap Ω z)) fixed).trans ?_
  change e.symm (W.restrictResidueMap Ω (IsLocalRing.residue _
    (algebraMap κ (W.restrict Ω).toValuationSubring (res b)))) = res b
  rw [W.restrictResidueMap_residue, W.restrictInclusion_constants]
  exact e.symm_apply_apply (res b)

attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

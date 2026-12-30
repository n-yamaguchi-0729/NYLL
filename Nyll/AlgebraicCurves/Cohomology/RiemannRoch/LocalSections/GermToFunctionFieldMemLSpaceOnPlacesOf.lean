/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Function-field germs as sections at the places of an open set -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem AlgebraicCurve.germToFunctionField_mem_lSpaceOn_placesOf
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C]
    (U : C.Opens) [Nonempty (U : C.Opens)] (s : Γ(C, U)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    (C.germToFunctionField U).hom s ∈
      AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c U) (0 : AlgebraicCurve.Divisor K
        C.functionField) := by
  intro
  rw [mem_lSpaceOn_iff]
  rintro v ⟨x, hxU, -, hvx⟩
  have hmem : C.germToFunctionField U s ∈ v.toValuationSubring := by
    change C.germToFunctionField U s ∈ v.toValuationSubring.toSubring
    rw [← hvx]
    exact ⟨C.presheaf.germ U x hxU s, C.algebraMap_germ_eq_germToFunctionField hxU s⟩
  simpa only [zero_apply, WithZero.exp_zero] using v.mem_iff_adicValuation_le_one.mp hmem

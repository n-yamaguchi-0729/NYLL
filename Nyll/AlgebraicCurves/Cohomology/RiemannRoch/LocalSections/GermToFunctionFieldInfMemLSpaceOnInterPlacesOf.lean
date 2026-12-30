/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Cohomology.LinearEquivCechH0CechH1SectionsOfRangeEqLSpaceOn
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermToFunctionFieldMemLSpaceOnPlacesOf

/-! # Function-field germs on the intersection of two opens -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.GermToFunctionFieldInfMemLSpace

theorem germToFunctionField_mem_lSpaceOn_placesOf_aux
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C]
    (U : C.Opens) [Nonempty (U : C.Opens)] (s : Γ(C, U)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    (C.germToFunctionField U).hom s ∈
      AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c U) (0 : AlgebraicCurve.Divisor K
        C.functionField) :=
  AlgebraicCurve.germToFunctionField_mem_lSpaceOn_placesOf c U s

theorem _root_.AlgebraicCurve.germToFunctionField_inf_mem_lSpaceOn_inter_placesOf
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (U V : C.Opens) [Nonempty (U ⊓ V : C.Opens)] (s : Γ(C, U ⊓ V)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    (C.germToFunctionField (U ⊓ V)).hom s ∈
      AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c U ∩ AlgebraicCurve.placesOf c V)
        (0 : AlgebraicCurve.Divisor K C.functionField) := by
  intro
  have hUV := placesOf_inf c U V
  simpa only [hUV] using germToFunctionField_mem_lSpaceOn_placesOf_aux c (U ⊓ V) s

end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.GermToFunctionFieldInfMemLSpace

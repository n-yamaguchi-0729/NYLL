/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

public import Nyll.AlgebraicCurves.Cohomology.LinearEquivCechH0CechH1

/-! # Overlap formula for the structure sheaf -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

theorem exists_linearEquiv_structureSheafH1_cechH1 {K : Type u} [Field K] {C
  : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1) :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    (∀ [Nonempty (𝒱.U0 ⊓ 𝒱.U1 : C.Opens)] (s : (𝒱.cover c).A01),
        (C.germToFunctionField (𝒱.U0 ⊓ 𝒱.U1)).hom s ∈
          AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c 𝒱.U0 ∩ AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField)) ∧
      ∃ e : (𝒱.structureSheafSections c).H1 ≃ₗ[K]
          AlgebraicCurve.cechH1 (AlgebraicCurve.placesOf c 𝒱.U0) (AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField),
        ∀ [Nonempty (𝒱.U0 ⊓ 𝒱.U1 : C.Opens)] (s : (𝒱.cover c).A01)
          (hs : (C.germToFunctionField (𝒱.U0 ⊓ 𝒱.U1)).hom s ∈
            AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c 𝒱.U0 ∩ AlgebraicCurve.placesOf c
              𝒱.U1)
              (0 : AlgebraicCurve.Divisor K C.functionField)),
          e (Submodule.Quotient.mk s) =
            Submodule.Quotient.mk ⟨(C.germToFunctionField (𝒱.U0 ⊓ 𝒱.U1)).hom s, hs⟩ := by
  intro alg
  exact (structureSheafComparison 𝒱 c h0 h1).2

end AlgebraicCurve

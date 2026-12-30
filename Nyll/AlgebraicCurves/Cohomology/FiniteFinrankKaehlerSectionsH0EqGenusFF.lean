/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineRegularDifferentials
public import Nyll.AlgebraicCurves.Cohomology.FiniteH0H1StructureSheafSmoothProperCurve
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDiffsEqGenusFF
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral

/-! # Global Kähler differentials measured by the function field genus -/

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

universe u

theorem finite_and_finrank_kaehlerSections_H0_eq_genusFF_of_isAlgClosed {K :
  Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover)
    (c : C ⟶ Spec (CommRingCat.of K)) [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    Module.Finite K (𝒱.kaehlerSections c).H0 ∧
      Module.finrank K (𝒱.kaehlerSections c).H0 = AlgebraicCurve.genusFF K C.functionField := by
  intro alg
  obtain ⟨left, right, _⟩ := properCurveCharts 𝒱 c
  obtain ⟨e, _⟩ :=
    𝒱.exists_linearEquiv_kaehlerSectionsH0_regularDifferentials_apply_eq_kaehlerToFunctionField c
  have : Algebra.EssFiniteType K C.functionField := essFiniteType_functionField c
  have : IsCurveOver K C.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c (RingEquiv.refl _) (fun _ => rfl)
  have data := finite_and_finrank_regularDiffs_eq_genusFF_of_isAlgClosed
    (K := K) (F := C.functionField)
  rw [regularDiffs_eq_regularDifferentials_of_perfectField] at data
  have finite := data.1
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans data.2⟩

end AlgebraicCurve

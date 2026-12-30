/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleDivisorRangeEqLSpaceOn
public import Nyll.AlgebraicCurves.Cohomology.FinrankH0H1SectionsOfRangeEqLSpaceOn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.UnitRangeEqLSpaceOnZero
public import Nyll.AlgebraicCurves.Models.FinrankH1SectionsOfUnitEqZeroFinrankH0EqOne
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.AlgebraicEquivalencePullbackIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! Invariance of the Euler characteristic under curve model isomorphisms. -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve.CurveModel

theorem nonempty_iso_unit_of_eulerChar_sectionsOf_eq_of_ratFunc
    (κ : Type u) [Field κ] [IsAlgClosed κ]
    (X : AlgebraicCurve.CurveModel κ (RatFunc κ)) (𝒱 : X.C.TwoAffineOpenCover)
    (L : X.C.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hχ : (Module.finrank κ (𝒱.sectionsOf X.toBase L).H0 : ℤ) -
        Module.finrank κ (𝒱.sectionsOf X.toBase L).H1 =
      (Module.finrank κ
        (𝒱.sectionsOf X.toBase (SheafOfModules.unit X.C.ringCatSheaf : X.C.Modules)).H0 : ℤ) -
        Module.finrank κ
          (𝒱.sectionsOf X.toBase (SheafOfModules.unit X.C.ringCatSheaf : X.C.Modules)).H1) :
    Nonempty (L ≅ (SheafOfModules.unit X.C.ringCatSheaf : X.C.Modules)) :=
  RelPicard.IsAlgEquivZero.trivialOfGenusZero X.toBase 𝒱
    (finrank_H1_sectionsOf_unit_eq_zero_and_finrank_H0_eq_one_of_ratFunc κ X 𝒱).1 hL
    ((RelPicard.isAlgEquivZero_iff_eulerChar_sectionsOf_eq κ X.toBase L hL 𝒱).mpr hχ)

end AlgebraicCurve.CurveModel

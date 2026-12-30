/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremPerfectField
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Divisors.Principal.InstHasCanonicalDivisorRatFuncPerfectField
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparatingRationalPresentation

/-! # The residue theorem for function fields of curves -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AlgebraicCurves.Differentials.Residues.Proofs
namespace ResidueTheorem_functionField_of_smoothOfRelativeDimension_one.FFP

theorem residueTheorem_of_isCurveOver (K F : Type*) [Field K] [PerfectField K] [Field F] [Algebra K
  F]
    [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)] [∀ w : AlgebraicCurve.Place K F,
      w.DCoordGenerates] :
    AlgebraicCurve.ResidueTheorem K F := by
  have : IsCurveOver K (RatFunc K) := instIsCurveOverRatFunc K
  have : HasCanonicalDivisor (K := K) (F := RatFunc K) :=
    instHasCanonicalDivisorRatFuncPerfectField K
  have : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial K))
  have : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  have : ∀ v : Place K (RatFunc K), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨alg, tower, finite, sep⟩ := IsCurveOver.exists_separating_ratFunc_algebra
    (K := K) (F := F)
  intro ω hω x
  exact residueTheorem_of_finite_separable (F := F) (residueTheorem_ratFunc_of_perfectField K) hω x

end ResidueTheorem_functionField_of_smoothOfRelativeDimension_one.FFP
end AlgebraicCurves.Differentials.Residues.Proofs

namespace AlgebraicCurve

open AlgebraicCurves.Differentials.Residues.Proofs
open ResidueTheorem_functionField_of_smoothOfRelativeDimension_one.FFP

theorem residueTheorem_functionField_of_smoothOfRelativeDimension_one
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [SmoothOfRelativeDimension 1 c] :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ [AlgebraicCurve.IsCurveOver k X.functionField]
      [∀ v : AlgebraicCurve.Place k X.functionField, v.DCoordGenerates]
      [AlgebraicCurve.HasCanonicalDivisor (K := k) (F := X.functionField)],
      AlgebraicCurve.ResidueTheorem k X.functionField := by
  intro alg curve generators canonical
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Algebra.EssFiniteType k X.functionField := essFiniteType_functionField c
  intro ω hω x
  exact residueTheorem_of_isCurveOver k X.functionField hω x

end AlgebraicCurve

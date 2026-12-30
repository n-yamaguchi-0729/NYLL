/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineRatFuncModel
import Nyll.AlgebraicCurves.Models.FunctionFields.FiniteFlatHomAlgHom

/-! # A finite projection to the projective line -/

@[expose] public section

open CategoryTheory AlgebraicGeometry IntermediateField

universe u

namespace AlgebraicCurve

/-- A separating coordinate gives a finite projection over the original field. -/
theorem exists_isFinite_hom_proj_of_isProper {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := K)
    ∃ φ : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K), IsFinite φ := by
  intro grading
  let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
  obtain ⟨curve, finite⟩ := literalCurveModel_functionField_properties c
  have : Algebra.Transcendental K C.functionField := genericTranscendence c
  obtain ⟨t, ht, degree, _⟩ :=
    exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
      (K := K) (F := C.functionField) IsCurveOver.finrank_kaehler
  let e := RatFunc.algEquivOfTranscendental t ht
  let j : RatFunc K →ₐ[K] C.functionField := (K⟮t⟯).val.comp e.toAlgHom
  have hj : j.toRingHom.Finite :=
    (RingHom.finite_algebraMap.mpr degree).comp e.toRingEquiv.finite
  obtain ⟨π, _, hπ, _⟩ := CurveModel.exists_finite_flat_hom_of_algHom
    (ProjSpace.projectiveLineRatFuncModel K) (literalCurveModel c) j hj.to_isIntegral hj
  exact ⟨π, hπ⟩

end AlgebraicCurve

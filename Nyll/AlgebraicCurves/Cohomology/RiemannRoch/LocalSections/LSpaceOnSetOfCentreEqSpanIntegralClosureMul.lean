/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.LSpaceOnSetOfCentreEqSpanIntegralClosure
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Places.ValuationRings.MemIntegralClosureIffPlace
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Integral sections at a point of an affine chart

The zero-divisor sections are the normalization of the stalk. Localization
of the chart normalization computes that ring at every point.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace AlgebraicCurve

open RegularSections

private theorem localized_normalization {A B K : Type u} [CommRing A] [CommRing B]
    [Field K] [Algebra A B] [Algebra A K] [Algebra B K] [IsScalarTower A B K]
    (S : Submonoid A) [IsLocalization S B] :
    (integralClosure B K : Set K) =
      (integralClosure A K : Set K) * Set.range (algebraMap B K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization S x
      (show IsIntegral B x from hx)
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units B s)
    refine Set.mem_mul.mpr ⟨s • x, hs, _, ⟨y, rfl⟩, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A B K,
      mul_comm _ x, mul_assoc, ← map_mul, hy, map_one, mul_one]
  · rintro ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩
    exact (integralClosure B K).mul_mem ((show IsIntegral A a from ha).tower_top (A := B))
      ((integralClosure B K).algebraMap_mem y)

theorem lSpaceOn_setOf_centre_eq_span_integralClosure_mul
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c]
    (hK : let := (AlgebraicCurve.baseToFunctionField c).toAlgebra; IsCurveOver k C.functionField)
    (U : C.Opens) [Nonempty U] (hUaff : IsAffineOpen U)
    (z : C) (hzU : z ∈ U) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    lSpaceOn (stalkCentres k z) 0 =
      Submodule.span k ((integralClosure Γ(C, U) C.functionField : Set C.functionField) *
        Set.range (algebraMap (C.presheaf.stalk z) C.functionField)) := by
  let := (baseToFunctionField c).toAlgebra
  have : IsCurveOver k C.functionField := hK
  have := essFiniteType_functionField c
  let p := hUaff.primeIdealOf ⟨z, hzU⟩
  let := C.presheaf.algebra_section_stalk (⟨z, hzU⟩ : U)
  have : IsScalarTower Γ(C, U) (C.presheaf.stalk z) C.functionField :=
    functionField_isScalarTower (U := U) (x := ⟨z, hzU⟩)
  have : IsLocalization.AtPrime (C.presheaf.stalk z) p.asIdeal :=
    hUaff.isLocalization_stalk ⟨z, hzU⟩
  have hc := stalk_constants U (constants c U) z hzU
  rw [← localized_normalization (K := C.functionField)
    (B := C.presheaf.stalk z) p.asIdeal.primeCompl]
  exact span_integral _ hc fun v =>
    ⟨fun hv t => v.mem_iff_adicValuation_le_one.mpr (hv t).1, dominates z v hc⟩

end AlgebraicCurve

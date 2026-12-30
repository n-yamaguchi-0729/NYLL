/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.NormTrace
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Compatibility of the trace with passage to the generic point -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- On a finite free extension of domains, a commuting square with fraction fields
preserves the trace. The finite free module is faithful since its ring is nonzero. -/
private theorem trace_fraction_square (R B F L : Type u)
    [CommRing R] [CommRing B] [IsDomain R] [IsDomain B] [Field F] [Field L]
    [Algebra R B] [Module.Free R B] [Module.Finite R B] [Algebra R F] [IsFractionRing R F]
    [Algebra B L] [IsFractionRing B L] [Algebra F L]
    (square : ∀ r : R, algebraMap B L (algebraMap R B r) =
      algebraMap F L (algebraMap R F r)) (b : B) :
    algebraMap R F (Algebra.trace R B b) = Algebra.trace F L (algebraMap B L b) := by
  let _ : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq (fun r => (square r).symm)
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have : Algebra.IsAlgebraic R B := Algebra.IsIntegral.isAlgebraic
  exact (Algebra.trace_localization (Rₘ := F) (Sₘ := L) R (nonZeroDivisors R) b).symm

theorem germToFunctionField_trace_eq_traceFunAlong_germToFunctionField
    {K : Type u} [Field K] {X Y : Scheme.{u}} (cX : X ⟶ Spec (.of K)) (cY : Y ⟶ Spec (.of K))
    [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X) [IsAffineHom π] (_hπ : π ≫ cX = cY)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [Nonempty (π ⁻¹ᵁ U : Y.Opens)] :
    let _ := (AlgebraicCurve.baseToFunctionField cX).toAlgebra
    let _ := (AlgebraicCurve.baseToFunctionField cY).toAlgebra
    let _ : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
    ∀ [Module.Free Γ(X, U) Γ(Y, π ⁻¹ᵁ U)] [Module.Finite Γ(X, U) Γ(Y, π ⁻¹ᵁ U)]
      (φ : X.functionField →ₐ[K] Y.functionField)
      (_hφπ : Y.fromSpecStalk (genericPoint Y) ≫ π =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
      (g : Γ(Y, π ⁻¹ᵁ U)),
      (X.germToFunctionField U).hom (Algebra.trace Γ(X, U) Γ(Y, π ⁻¹ᵁ U) g) =
        AlgebraicCurve.traceFunAlong φ ((Y.germToFunctionField (π ⁻¹ᵁ U)).hom g) := by
  intro _ _ _ _ _ φ square g
  let _ := (AlgebraicCurve.baseToFunctionField cX).toAlgebra
  let _ := (AlgebraicCurve.baseToFunctionField cY).toAlgebra
  let _ := (π.app U).hom.toAlgebra
  let _ := AlgebraicCurve.algebraAlong φ
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsFractionRing Γ(Y, π ⁻¹ᵁ U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage π)
  exact trace_fraction_square Γ(X, U) Γ(Y, π ⁻¹ᵁ U) X.functionField Y.functionField
    (AlgebraicCurve.germToFunctionField_app_eq_of_fromSpecStalk_comp_eq π φ.toRingHom square U) g

end AlgebraicGeometry

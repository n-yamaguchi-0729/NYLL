/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.ArithmeticBoundary
public import Nyll.SchemeTheory.Fibers.BaseIsomorphism
public import Nyll.SchemeTheory.FunctionFields.IntegerBase
public import Nyll.SchemeTheory.Divisors.CartierBoundaryComponents

/-! # Horizontal divisors and integral generic boundary components over the integers -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

attribute [local instance] uliftIntegerBaseIsDomain

namespace AlgebraicGeometry.CartierBoundary

/-- Every prime component of `D` dominates `Spec ℤ`. -/
def IsHorizontal {X : Scheme.{u}} (D : X.EffectiveCartierDivisor) : Prop :=
  D.IsHorizontalOver (specULiftZIsTerminal.from X)

/-- Geometric integrality of each reduced boundary component's generic fiber
over `ℚ`, rather than geometric integrality of the entire arithmetic morphism. -/
def HasGeometricallyIntegralGenericComponents {X : Scheme.{u}}
    (I : X.IdealSheafData) : Prop :=
  ∀ (Z : Set I.subscheme) (hZ : Z ∈ irreducibleComponents I.subscheme),
    GeometricallyIntegral
      ((I.componentToBase (specULiftZIsTerminal.from X) Z hZ).fiberToSpecResidueField
        (genericPoint (Spec (CommRingCat.of (ULift.{u} ℤ)))))

/-- Horizontality in universe zero is exactly the original density condition over `Spec ℤ`. -/
theorem isHorizontal_iff_original {X : Scheme.{0}}
    (D : X.EffectiveCartierDivisor) :
    IsHorizontal D ↔ D.IsHorizontalOver (specZIsTerminal.from X) := by
  unfold IsHorizontal Scheme.EffectiveCartierDivisor.IsHorizontalOver
  apply forall_congr'
  intro Z
  apply forall_congr'
  intro hZ
  simpa only [Scheme.IdealSheafData.componentToBase, Category.assoc,
    specULiftZ_from_comp_isoOriginal] using
      (Scheme.Hom.denseRange_comp_iso_iff
        (D.val.componentToBase (specULiftZIsTerminal.from X) Z hZ) specULiftZIsoOriginal).symm

/-- The component generic-fiber condition is unchanged under the actual integer-base iso. -/
theorem hasGeometricallyIntegralGenericComponents_iff_original {X : Scheme.{0}}
    (I : X.IdealSheafData) :
    HasGeometricallyIntegralGenericComponents I ↔
      ∀ (Z : Set I.subscheme) (hZ : Z ∈ irreducibleComponents I.subscheme),
        GeometricallyIntegral
          ((I.componentToBase (specZIsTerminal.from X) Z hZ).fiberToSpecResidueField
            (genericPoint (Spec (CommRingCat.of ℤ)))) := by
  unfold HasGeometricallyIntegralGenericComponents
  apply forall_congr'
  intro Z
  apply forall_congr'
  intro hZ
  have hcomp : I.componentToBase (specULiftZIsTerminal.from X) Z hZ ≫ specULiftZIsoOriginal.hom =
      I.componentToBase (specZIsTerminal.from X) Z hZ := by
    simp only [Scheme.IdealSheafData.componentToBase, Category.assoc,
      specULiftZ_from_comp_isoOriginal]
  rw [← hcomp]
  exact Scheme.Hom.geometricallyIntegral_genericFiber_comp_iso_iff
    (I.componentToBase (specULiftZIsTerminal.from X) Z hZ) specULiftZIsoOriginal

end AlgebraicGeometry.CartierBoundary

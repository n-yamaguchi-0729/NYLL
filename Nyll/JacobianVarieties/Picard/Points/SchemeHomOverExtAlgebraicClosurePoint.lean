/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Nyll.SchemeTheory.RingTheory.Localization.RationalLocalization
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
import Nyll.AlgebraicCurves.Geometry.Schemes.Points.SchemeHomOverExtAlgebraicClosurePoint
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# Geometric-point extensionality over a localized integer ring

Smoothness over the reduced affine base gives reducedness of the representing scheme.
Geometric-point extensionality then identifies morphisms agreeing on algebraic-closure-valued
  points.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicGeometry.RelPicard

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

theorem schemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced
    (ℓ : ℕ) [Fact ℓ.Prime]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of ↥(Rat.LocalizationAt ℓ)))
    (D : RelativePic0Designation ↥(Rat.LocalizationAt ℓ) c)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase)
    [IsReduced D.P]
    (φ ψ : SchemeHomOver D.toBase D.toBase)
    (h : ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom
        (algebraMap ↥(Rat.LocalizationAt ℓ) (AlgebraicClosure ℚ)))) D.toBase,
      x.val ≫ φ.val = x.val ≫ ψ.val) :
    φ = ψ := by
  have : IsFractionRing (Rat.LocalizationAt ℓ) ℚ := Rat.LocalizationAt.isFractionRing ℓ
  exact AlgebraicGeometry.SchemeHomOver.ext_of_forall_algebraicClosure_point_of_isReduced_of_flat
    ℚ (AlgebraicClosure ℚ) φ ψ h

theorem schemeHomOver_ext_of_forall_algebraicClosure_point
    (ℓ : ℕ) [Fact ℓ.Prime]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of ↥(Rat.LocalizationAt ℓ)))
    (D : RelativePic0Designation ↥(Rat.LocalizationAt ℓ) c)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase)
    (φ ψ : SchemeHomOver D.toBase D.toBase)
    (h : ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom
        (algebraMap ↥(Rat.LocalizationAt ℓ) (AlgebraicClosure ℚ)))) D.toBase,
      x.val ≫ φ.val = x.val ≫ ψ.val) :
    φ = ψ := by
  let _ : Smooth D.toBase := hsm
  let _ : IsProper D.toBase := hpr
  let _ : IsReduced D.P := AlgebraicGeometry.isReduced_of_smooth_of_isAffine D.toBase
  exact RelPicard.schemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced
    ℓ c D hsm hpr φ ψ h
end AlgebraicGeometry.RelPicard
end ProofImplementation

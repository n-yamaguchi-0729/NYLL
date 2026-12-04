/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ArithmeticProjectiveLine.Coordinates.RationalProjectiveCoordinates
public import Nyll.ArithmeticProjectiveLine.Coordinates.SixSectionBound
public import Nyll.ArithmeticProjectiveLine.Sections.IntegralCoordinateChange
public import Nyll.ArithmeticProjectiveLine.Coverings.SectionComplementQuotient
public import Nyll.ArithmeticProjectiveLine.Sections.StandardAffineChart
public import Nyll.ArithmeticProjectiveLine.Sections.TwoSectionComplement
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A quadratic quotient for the complement of seven or more rational sections

Among at least seven distinct rational boundary points, two primitive coordinate pairs
have nonzero determinant divisible by four. The resulting quadratic cover gives a
continuous quotient of order two at every geometric point of the integral complement.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry

namespace ArithmeticProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The complement of at least seven
rational sections has a continuous cyclic quotient of order two at every
geometric base point. The open is constructed as the finite intersection
of the complements of the actual section equations. -/
theorem exists_surjective_cyclicTwo_of_seven_le_boundary_card
    (A : Finset (Projectivization ℚ (ℚ × ℚ))) (hcard : 7 ≤ A.card)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶
      (A.inf fun a => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
        (linearSectionEquation (rationalPointNumerator a)
          (rationalPointDenominator a))).toScheme) :
    ∃ φ : π₁ᵉᵗ(ξ) →ₜ* Multiplicative (ZMod 2), Function.Surjective φ := by
  classical
  have hsize : 6 < Fintype.card ↥A := by
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by decide : 6 < 7) hcard
  obtain ⟨a, b, hab, hfour⟩ :=
    exists_four_dvd_coordinateDeterminant_of_six_lt_card
      (ι := ↥A) (fun a => rationalPointNumerator a.val)
      (fun a => rationalPointDenominator a.val)
      (fun a => rationalPointCoordinates_isCoprime a.val) hsize
  have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  exact exists_surjective_cyclicTwo_of_four_dvd_delta_in_boundary A
    a.val b.val a.property b.property hne
    ((rationalPointDelta_dvd_iff 4 a.val b.val).mpr hfour) ξ

end ArithmeticProjectiveLine

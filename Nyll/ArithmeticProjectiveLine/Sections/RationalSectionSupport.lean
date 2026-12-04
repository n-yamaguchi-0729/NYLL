/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ArithmeticProjectiveLine.Coordinates.RationalProjectiveCoordinates
public import Nyll.ArithmeticProjectiveLine.Sections.StandardAffineChart
public import Nyll.ArithmeticProjectiveLine.Sections.TwoSectionComplement
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Homogeneous supports of rational sections

The support is the actual homogeneous zero locus of the primitive equation
`v*T₀-u*T₁` in the integral projective line. Pulling it back along the
coefficient morphism computes the same equation over the new coefficient
ring. This supplies one common geometric definition for Lemmas 2.3 and 2.4
of Shimizu and Yamaguchi,
[On branched coverings of the projective line over the integers](https://arxiv.org/abs/2608.15057v1).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry

namespace ArithmeticProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The support of the integral section with the given rational projective point,
as the zero locus of its primitive homogeneous equation. -/
def rationalSectionSupport (a : Projectivization ℚ (ℚ × ℚ)) :
    Set (ProjectiveLine ℤ) :=
  ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
    {linearSectionEquation (rationalPointNumerator a) (rationalPointDenominator a)}

/-- The coefficient morphism pulls a rational section support back to the
zero locus of its primitive equation over the new ring. -/
theorem mem_rationalSectionSupport_baseChange_iff (R : Type) [CommRing R]
    (a : Projectivization ℚ (ℚ × ℚ)) (x : ProjectiveLine R) :
    (ProjSpace.map ℤ R 1) x ∈ rationalSectionSupport a ↔
      linearSectionEquation (rationalPointNumerator a : R)
        (rationalPointDenominator a : R) ∈ x.asHomogeneousIdeal := by
  refine (ProjectiveSpectrum.mem_zeroLocus
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) ((ProjSpace.map ℤ R 1) x)
    {linearSectionEquation (rationalPointNumerator a) (rationalPointDenominator a)}).trans ?_
  rw [Set.singleton_subset_iff]
  change MvPolynomial.map (algebraMap ℤ R)
      (linearSectionEquation (rationalPointNumerator a) (rationalPointDenominator a)) ∈
        x.asHomogeneousIdeal ↔ _
  simp only [linearSectionEquation, map_sub, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X, algebraMap_int_eq, Int.coe_castRingHom]

end ArithmeticProjectiveLine

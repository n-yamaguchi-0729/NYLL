/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.ArithmeticProjectiveLine.Valuations.IntegerPrimeValuation
public import Nyll.ArithmeticProjectiveLine.Coordinates.RationalProjectiveCoordinates
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.IntegralSectionIntersection
public import Nyll.ArithmeticProjectiveLine.SpecialFiber.IntegralSectionPrimePoint
public import Nyll.ArithmeticProjectiveLine.Sections.RationalSection
public import Nyll.ArithmeticProjectiveLine.Sections.RationalSectionSupport
public import Nyll.ArithmeticProjectiveLine.Sections.StandardAffineChart
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.RationalSectionIntersectionLength
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Set.Image
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Intersection length at a point of the special fibre

A point on a rational section in the prime special fibre maps to the point of the
integral section over that prime. Transport of the intersection ideal identifies
its length with the prime-adic valuation of the determinant.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithmeticProjectiveLine

private theorem specialFiber_projection_eq_integerPrimePoint
    (p : ℕ) [Fact p.Prime] (y : ProjectiveLine (ZMod p)) :
    ProjSpace.π ℤ 1 (ProjSpace.map ℤ (ZMod p) 1 y) = integerPrimePoint p := by
  have hcomp : ProjSpace.map ℤ (ZMod p) 1 ≫ ProjSpace.π ℤ 1 =
      ProjSpace.π (ZMod p) 1 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (ZMod p))) :=
    specZIsTerminal.hom_ext _ _
  change (ProjSpace.map ℤ (ZMod p) 1 ≫ ProjSpace.π ℤ 1) y = _
  rw [hcomp, Scheme.Hom.comp_apply]
  have hy : ProjSpace.π (ZMod p) 1 y = (⊥ : PrimeSpectrum (ZMod p)) :=
    Subsingleton.elim _ _
  rw [hy]
  apply PrimeSpectrum.ext
  ext z
  change algebraMap ℤ (ZMod p) z ∈ (⊥ : Ideal (ZMod p)) ↔
    z ∈ Ideal.span ({(p : ℤ)} : Set ℤ)
  rw [Ideal.mem_bot, Ideal.mem_span_singleton]
  simpa only [algebraMap_int_eq, Int.coe_castRingHom] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd z p)

/-- Any point on an original rational section in the prime special fibre
has exactly the section's original integral point over `(p)` as its image. -/
theorem specialFiber_image_eq_rationalSection_primePoint
    (p : ℕ) [Fact p.Prime] (b : Projectivization ℚ (ℚ × ℚ))
    (y : ProjectiveLine (ZMod p))
    (hy : ProjSpace.map ℤ (ZMod p) 1 y ∈ rationalSectionSupport b) :
    ProjSpace.map ℤ (ZMod p) 1 y = rationalSection b (integerPrimePoint p) := by
  rw [← range_rationalSection] at hy
  obtain ⟨q, hq⟩ := hy
  have hbase := congrArg (ProjSpace.π ℤ 1) hq
  rw [← Scheme.Hom.comp_apply, rationalSection_comp_π] at hbase
  exact hq.symm.trans (congrArg (rationalSection b)
    (hbase.trans (specialFiber_projection_eq_integerPrimePoint p y)))

/-- The original local intersection length at the image of any
special-fibre point on the second section is the paper's determinant
valuation. A common point of the two sections is a special case; no choice
of coordinates or a preassigned equality of points is required. -/
theorem rationalSectionIntersection_length_at_specialFiber_point
    (p : ℕ) [Fact p.Prime] (a b : Projectivization ℚ (ℚ × ℚ)) (hab : a ≠ b)
    (y : ProjectiveLine (ZMod p))
    (hy : ProjSpace.map ℤ (ZMod p) 1 y ∈ rationalSectionSupport b) :
    let x : ProjectiveLine ℤ := ProjSpace.map ℤ (ZMod p) 1 y
    Module.length ((ProjectiveLine ℤ).presheaf.stalk x)
      ((ProjectiveLine ℤ).presheaf.stalk x ⧸ rationalSectionIntersectionIdeal a b x) =
        (padicValInt p (rationalPointDelta a b) : ℕ∞) := by
  intro x
  have hpoint : x = rationalSection b (integerPrimePoint p) :=
    specialFiber_image_eq_rationalSection_primePoint p b y hy
  have hlength := congrArg (fun z : ProjectiveLine ℤ =>
    Module.length ((ProjectiveLine ℤ).presheaf.stalk z)
      ((ProjectiveLine ℤ).presheaf.stalk z ⧸ rationalSectionIntersectionIdeal a b z)) hpoint
  exact hlength.trans (rationalSectionIntersection_length p a b hab)

end ArithmeticProjectiveLine

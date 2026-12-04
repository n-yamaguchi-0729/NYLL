/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale
public import Nyll.SchemeTheory.Divisors.Basic
public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.ArithmeticProjectiveLine.Coordinates.RationalProjectiveCoordinates
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.InfinityChartStalk
public import Nyll.ArithmeticProjectiveLine.Sections.IntegralCoordinateChange
public import Nyll.ArithmeticProjectiveLine.Sections.IntegralSection
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.LocalizedInfinityIntersection
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.PadicSectionParameters
public import Nyll.ArithmeticProjectiveLine.SpecialFiber.PadicSectionPoint
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.ProjectiveInfinityIntersection
public import Nyll.ArithmeticProjectiveLine.Sections.RationalSection
public import Nyll.ArithmeticProjectiveLine.Sections.SectionBaseChangeCoordinateTransport
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.SectionBaseChangeStalk
public import Nyll.ArithmeticProjectiveLine.Sections.StandardAffineChart
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Image
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A section equation among two actual p-adic local parameters

The inverse Bezout coordinate isomorphism transports a concrete two-parameter
system from the p-adic infinity point. Its first parameter generates the
actual pulled-back rational-section ideal. Thus both the local dimension and
the single-component normal-crossing assertion come from one construction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Polynomial

namespace ArithmeticProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

/-- At its own closed p-adic point, the original rational section is the first
member of a concrete two-element regular system of parameters. -/
theorem rationalSectionPadicPoint_parameters
    (p : ℕ) [hp : Fact p.Prime] (a : Projectivization ℚ (ℚ × ℚ)) :
    (ProjectiveLine ℤ_[p]).IsRegularAt (rationalSectionPadicPoint p a) ∧
      ∃ t : Fin 2 → (ProjectiveLine ℤ_[p]).presheaf.stalk (rationalSectionPadicPoint p a),
        Scheme.IsRegularSystemOfParameters t ∧
          ((rationalSection a).ker.comap (ProjSpace.map ℤ ℤ_[p] 1)).stalkIdeal
            (rationalSectionPadicPoint p a) = Ideal.span {t 0} := by
  let ha : IsCoprime (rationalPointNumerator a) (rationalPointDenominator a) :=
    rationalPointCoordinates_isCoprime a
  let e : ProjectiveLine ℤ_[p] ≅ ProjectiveLine ℤ_[p] :=
    integralCoordinateChange (rationalPointNumerator a : ℤ_[p])
      (rationalPointDenominator a : ℤ_[p]) (ha.choose : ℤ_[p])
      (ha.choose_spec.choose : ℤ_[p])
      (intCast_bezoutIdentity ℤ_[p] (rationalPointNumerator a) (rationalPointDenominator a)
        ha.choose ha.choose_spec.choose ha.choose_spec.choose_spec)
  let y : ProjectiveLine ℤ_[p] := projectiveInfinityPoint ℤ_[p]
  let I : (ProjectiveLine ℤ_[p]).IdealSheafData :=
    (rationalSection a).ker.comap (ProjSpace.map ℤ ℤ_[p] 1)
  let J : (ProjectiveLine ℤ_[p]).IdealSheafData :=
    (integralSection 1 0 1 0 (by decide)).ker.comap (ProjSpace.map ℤ ℤ_[p] 1)
  have hpull : I.comap e.inv = J :=
    integralSection_baseChange_ker_comap_coordinateChange_inv_self ℤ_[p]
      (rationalPointNumerator a) (rationalPointDenominator a)
      ha.choose ha.choose_spec.choose ha.choose_spec.choose_spec
  let S : Type := ProjectiveInfinityLocalRing ℤ_[p]
  let F : (ProjectiveLine ℤ_[p]).presheaf.stalk (e.inv y) ≃+* S :=
    (asIso (e.inv.stalkMap y)).commRingCatIsoToRingEquiv
  let g : ℤ_[p][X] →+* S := infinityChartGerm ℤ_[p]
  let s : Fin 2 → S :=
    ![g Polynomial.X,
      g (Polynomial.C ((p : ℤ) : ℤ_[p]) - Polynomial.C ((1 : ℤ) : ℤ_[p]) * Polynomial.X)]
  have hs : Scheme.IsRegularSystemOfParameters s :=
    padicProjectiveInfinitySection_isRegularSystemOfParameters p 1 p
      (Int.natCast_ne_zero.mpr hp.out.ne_zero) padicValInt_self
  have hJ : J.stalkIdeal y = Ideal.span {s 0} := by
    have h : J.stalkIdeal y =
        Ideal.span {(g (Polynomial.C (0 : ℤ_[p]) -
          Polynomial.C (1 : ℤ_[p]) * Polynomial.X))} :=
      integralSection_baseChange_stalkIdeal_eq ℤ_[p] 1 0 1 0
        (by decide) (infinityChartClosedPoint ℤ_[p])
    simpa only [map_zero, map_one, one_mul, zero_sub, map_neg,
      Ideal.span_singleton_neg, s, Matrix.cons_val_zero] using h
  have hmap : (I.stalkIdeal (e.inv y)).map F.toRingHom = J.stalkIdeal y := by
    rw [← hpull]
    exact (Scheme.IdealSheafData.stalkIdeal_comap_of_isAffineHom I e.inv y).symm
  have hround : ((I.stalkIdeal (e.inv y)).map F.toRingHom).map F.symm.toRingHom =
      I.stalkIdeal (e.inv y) := Ideal.map_of_equiv F
  have hI := hround.symm.trans (congrArg (Ideal.map F.symm.toRingHom) (hmap.trans hJ))
  rw [Ideal.map_span, Set.image_singleton] at hI
  have hparameters : Scheme.IsRegularSystemOfParameters (F.symm ∘ s) :=
    hs.map_ringEquiv F.symm
  have : IsNoetherianRing S :=
    isNoetherianRing_of_ringEquiv (InfinityChartLocalRing ℤ_[p])
      (projectiveInfinityStalkEquiv ℤ_[p]).symm
  have : IsNoetherianRing ((ProjectiveLine ℤ_[p]).presheaf.stalk (e.inv y)) :=
    isNoetherianRing_of_ringEquiv S F.symm
  have hregular : (ProjectiveLine ℤ_[p]).IsRegularAt (e.inv y) :=
    EtaleFundamentalGroups.Kummer.isRegularLocalRing_of_regularSystem
      (List.ofFn (F.symm ∘ s)) hparameters.1 hparameters.2
  exact ⟨hregular, F.symm ∘ s, hparameters, hI⟩

/-- A single original rational section has strict normal crossings at its
closed p-adic point, with no assumption on any second section. -/
theorem rationalSection_padic_isStrictNormalCrossingsAt
    (p : ℕ) [Fact p.Prime] (a : Projectivization ℚ (ℚ × ℚ)) :
    ((rationalSection a).ker.comap (ProjSpace.map ℤ ℤ_[p] 1)).IsStrictNormalCrossingsAt
      (rationalSectionPadicPoint p a) := by
  obtain ⟨hregular, t, ht, hideal⟩ := rationalSectionPadicPoint_parameters p a
  refine ⟨hregular, 2, 1, t, by decide, by decide, ht, ?_⟩
  have hproduct : Scheme.initialParameterProduct t 1 (by decide) = t 0 := by
    simp only [Scheme.initialParameterProduct, Fin.prod_univ_one, Fin.castLE_zero]
  rw [hproduct]
  exact hideal

end ArithmeticProjectiveLine

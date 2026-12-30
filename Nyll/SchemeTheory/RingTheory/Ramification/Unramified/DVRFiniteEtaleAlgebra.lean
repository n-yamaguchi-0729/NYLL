/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Normalization.IntegralClosure.FiniteProduct
public import StacksFrontier.RingTheory.DiscreteValuationRing.UnramifiedIffEtaleIntegralClosure
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Unramified normalization of a finite étale generic fibre

A finite étale algebra over a fraction field is a product of its actual
maximal-ideal quotient fields. The normalization in that algebra therefore
splits as the product of the normalizations in those fields. Over a DVR, the
ramification-index-one and separable-residue-extension conditions on every
field factor make the whole normalization finite étale.

This supplies the algebraic
extension at a codimension-one point used in
[Stacks Project, Tag 0H2W](https://stacks.math.columbia.edu/tag/0H2W).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace SchemeTheory

attribute [local instance] Ideal.Quotient.field

/-- A finite étale algebra over a DVR's fraction field has finite étale
normalization when each of its actual field factors is unramified over the
DVR. The hypothesis consists of residue separability and ramification index
one at the maximal primes of each field factor's integral closure. -/
theorem finite_etale_integralClosure_of_finiteEtale_unramifiedOverDVR
    (R : Type u) (K : Type v) (A : Type w)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    [Module.Finite K A] [Algebra.Etale K A]
    (h : ∀ m : MaximalSpectrum A,
      IsDiscreteValuationRing.IsUnramifiedWithRespectTo R K (A ⧸ m.asIdeal)) :
    Module.Finite R (integralClosure R A) ∧
      Algebra.Etale R (integralClosure R A) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  have hfactor (m : MaximalSpectrum A) :
      Module.Finite R (integralClosure R (A ⧸ m.asIdeal)) ∧
        Algebra.Etale R (integralClosure R (A ⧸ m.asIdeal)) :=
    ⟨IsIntegralClosure.finite R K (A ⧸ m.asIdeal) _,
      (IsDiscreteValuationRing.isUnramifiedWithRespectTo_iff_etale_integralClosure
        R K (A ⧸ m.asIdeal) (integralClosure R (A ⧸ m.asIdeal))).mp (h m)⟩
  have : ∀ m : MaximalSpectrum A,
      Module.Finite R (integralClosure R (A ⧸ m.asIdeal)) :=
    fun m => (hfactor m).1
  have : ∀ m : MaximalSpectrum A,
      Algebra.Etale R (integralClosure R (A ⧸ m.asIdeal)) :=
    fun m => (hfactor m).2
  let e := integralClosureFactorsEquiv R A
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    Algebra.Etale.of_equiv e.symm⟩

end SchemeTheory

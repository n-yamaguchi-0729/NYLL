/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.HigherRadicalActualFactor
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.Basic

/-!
# The standard Kummer morphism and its étale restriction

For a positive exponent `n` invertible in `A`, the actual map
`Spec (A[X] / (X ^ n - f)) → Spec A` is finite, flat, and locally of finite
presentation, with rank `n` at every point. Its coordinate algebra is free.
The actual localization map `A_f → (A[X] / (X ^ n - f))_f` is finite étale.

The proof uses the fixed Stacks standard cover, whose defining quotient and
localization map are the ones appearing here.

This supplies the finite-locally-free and étale-away conclusions of Stacks
Project, Example 58.31.4. The codimension-one normalization and ramification
calculations are in `ReducedBoundary`; the scheme-level tame conclusion is
not asserted here.
https://stacks.math.columbia.edu/tag/0EYF
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial AlgebraicGeometry
open scoped TensorProduct

universe u

/-- Inverting the radicand in the original root algebra gives a finite
étale map from the corresponding localization of the original base. -/
theorem finite_etale_awayMap_adjoinRoot
    {A : Type u} [CommRing A] {n : ℕ} (hn : 0 < n)
    (hnUnit : IsUnit (n : A)) (f : A) :
    let B := AdjoinRoot (X ^ n - C f)
    (Localization.awayMap (algebraMap A B) f).Finite ∧
      (Localization.awayMap (algebraMap A B) f).Etale := by
  intro B
  let hne : NeZero n := ⟨hn.ne'⟩
  let φ := CommRingCat.ofHom (Localization.awayMap (algebraMap A B) f)
  have hfinite : IsFinite (Spec.map φ) :=
    @standardTamelyRamifiedCover_isFinite A _ f n hne
  have hetale : Etale (Spec.map φ) :=
    @standardTamelyRamifiedCover_etale A _ f n hne hnUnit
  exact ⟨(IsFinite.SpecMap_iff φ).mp hfinite,
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).mp hetale⟩

/-- The literal standard Kummer morphism is finite locally free of rank
`n`, expressed by freeness of its affine coordinate algebra and the native
finite, flat, finite-presentation, and scheme-rank predicates. Its literal
localization away from `f` is finite étale.

The ambient ring may be reducible or even the zero ring; the rank assertion
is quantified over its points. -/
theorem standardKummerCover_finiteFlat_and_etaleAway
    {A : Type u} [CommRing A] {n : ℕ} (hn : 0 < n)
    (hnUnit : IsUnit (n : A)) (f : A) :
    let B := AdjoinRoot (X ^ n - C f)
    let π := Spec.map (CommRingCat.ofHom (algebraMap A B))
    let πAway := Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap A B) f))
    Module.Free A B ∧ IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      (∀ x : PrimeSpectrum A, π.finrank x = n) ∧ IsFinite πAway ∧ Etale πAway := by
  intro B π πAway
  let hne : NeZero n := ⟨hn.ne'⟩
  have : Module.Finite A B := @standardTamelyRamifiedAlgebra_finite A _ f n hne
  have : Module.Free A B := @standardTamelyRamifiedAlgebra_free A _ f n hne
  have hmorphism : IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π :=
    @standardTamelyRamifiedMorphism_finiteLocallyFree A _ f n hne
  obtain ⟨hAwayFinite, hAwayEtale⟩ := finite_etale_awayMap_adjoinRoot hn hnUnit f
  refine ⟨inferInstance, hmorphism.1, hmorphism.2.1, hmorphism.2.2, ?_, ?_, ?_⟩
  · intro x
    have : Nontrivial A := x.nontrivial
    change (Spec.map (CommRingCat.ofHom (algebraMap A B))).finrank x = n
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    exact @standardTamelyRamifiedAlgebra_finrank A _ ‹Nontrivial A› f n hne
  · exact (IsFinite.SpecMap_iff (CommRingCat.ofHom
      (Localization.awayMap (algebraMap A B) f))).mpr hAwayFinite
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hAwayEtale

end EtaleFundamentalGroups.Kummer

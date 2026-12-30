/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Finite
import Nyll.SchemeTheory.Morphisms.ProperNormalization
import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ProperFlatGeomReduced

/-! # Global sections via the finite étale factor of Stein factorization -/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Over an affine base the first Stein map induces an isomorphism on
global sections, so the second map computes the original section algebra. -/
theorem finite_etale_appTop_of_proper_flat_geometricallyReduced
    {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f] :
    f.appTop.hom.Finite ∧ f.appTop.hom.Etale := by
  have h := Stacks.SteinFactorization.isFinite_and_etale_fromNormalization_of_properFlat f
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hAffine : IsAffine f.normalization ∧ f.fromNormalization.appTop.hom.Finite ∧
      f.fromNormalization.appTop.hom.Etale :=
    (HasAffineProperty.iff_of_isAffine
      (P := (@IsFiniteEtale : MorphismProperty Scheme.{u}))
      (Q := affineAnd RingHom.FiniteEtale) (f := f.fromNormalization)).mp
        (IsFiniteEtale.of_stacks h)
  obtain ⟨_, hfin, het⟩ := hAffine
  have hApp : f.fromNormalization.appTop ≫ f.toNormalization.appTop = f.appTop := by
    rw [← Scheme.Hom.comp_appTop, f.toNormalization_fromNormalization]
  rw [← hApp]
  exact ⟨(RingHom.finite_respectsIso.cancel_right_isIso
      f.fromNormalization.appTop f.toNormalization.appTop).mpr hfin,
    (RingHom.Etale.respectsIso.cancel_right_isIso
      f.fromNormalization.appTop f.toNormalization.appTop).mpr het⟩

end AlgebraicGeometry

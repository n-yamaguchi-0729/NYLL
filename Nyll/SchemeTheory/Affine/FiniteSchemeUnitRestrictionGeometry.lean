/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.FiniteSchemeUnitRestriction
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitRestrictionFibers

/-! # Geometry of unit restriction for actual finite closed subschemes -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeTheory.Affine.FiniteScheme

variable {K : Type u} [Field K] {D D' : Scheme.{u}}
  (q : D ⟶ Spec (CommRingCat.of K)) (q' : D' ⟶ Spec (CommRingCat.of K))
  (j : D' ⟶ D) (w : j ≫ q = q')

/-- Restriction of actual global sections with their original coefficient actions. -/
def coordinateRestriction : coordinateAlgebra q →ₐ[K] coordinateAlgebra q' :=
  ((algΓ (CommRingCat.of K)).map (Over.homMk j w)).unop.hom

variable [IsFinite q] [IsClosedImmersion j]

/-- The closed inclusion supplies surjectivity of the actual coordinate homomorphism. -/
theorem coordinateRestriction_surjective :
    Function.Surjective (coordinateRestriction q q' j w) := by
  have : IsAffine D := isAffine_of_isAffineHom q
  change Function.Surjective j.appTop.hom
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine j).2

end SchemeTheory.Affine.FiniteScheme

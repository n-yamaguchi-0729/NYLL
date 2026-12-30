/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralFieldDescent

import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres

/-! # Geometric integrality from algebraically closed fibres -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.geometricallyIntegral_of_forall_isAlgClosed_isIntegral_pullback
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType
      f]
    (hgeo : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R)),
      AlgebraicGeometry.IsIntegral (pullback f s)) :
    GeometricallyIntegral f := by
  exact (geometricallyIntegral_iff_forall_isAlgClosed f).mpr hgeo

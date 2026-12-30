/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.SchemeTheory.Fibers.ClosedPointConnected
public import Nyll.SchemeTheory.Affine.SpecFlatBaseChangeSections
public import Nyll.SchemeTheory.Morphisms.ProperGlobalSectionsFinite
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.IsIsoAppTop

/-! # Connected fibres from Stein factorization -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

theorem geometricallyConnected_of_isProper_of_bijective_appTop
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsProper f] (hf : Function.Bijective f.appTop) : GeometricallyConnected f := by
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hf
  exact Stacks.SteinFactorization.geometricallyConnected_of_isIso_appTop f

end AlgebraicGeometry

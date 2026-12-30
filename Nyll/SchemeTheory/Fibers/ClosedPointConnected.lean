/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.IsIsoAppTop

/-!
# Closed fibres of proper maps with unchanged global functions

The first morphism of the Stein factorization has geometrically connected
fibres. For a bijection on global functions the finite factor is an isomorphism.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Stacks Tag 03H2, specialized to the underlying closed fibre. -/
theorem isPreconnected_preimage_closedPoint_of_isProper_of_bijective_appTop
    {A : Type u} [CommRing A] [IsLocalRing A]
    {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of A)) [IsProper q]
    (hq : Function.Bijective q.appTop) :
    _root_.IsPreconnected (q ⁻¹' {IsLocalRing.closedPoint A}) := by
  have : IsIso q.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hq
  have : GeometricallyConnected q :=
    Stacks.SteinFactorization.geometricallyConnected_of_isIso_appTop q
  exact (q.isConnected_preimage_singleton (IsLocalRing.closedPoint A)).isPreconnected

end AlgebraicGeometry

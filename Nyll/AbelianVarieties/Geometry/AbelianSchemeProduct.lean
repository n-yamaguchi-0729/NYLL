/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product

import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral

/-! # Fibre products of abelian schemes -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace GoodReductionJacobian

/-- The fibre product of two abelian schemes over the same ring is an abelian scheme. -/
theorem AbelianSchemePropertyBundle.prodStr_commRing
    {R : Type u} [CommRing R] {B C : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    {h : C ⟶ Spec (CommRingCat.of R)} (hB : AbelianSchemePropertyBundle R g)
    (hC : AbelianSchemePropertyBundle R h) :
    AbelianSchemePropertyBundle R (prodStr g h) := by
  have : Smooth g := hB.smooth
  have : Smooth h := hC.smooth
  have : IsProper g := hB.proper
  have : IsProper h := hC.proper
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  have : UniversallyOpen h := UniversallyOpen.of_flat h
  have : GeometricallyConnected g := hB.geometricallyConnected_of_commRing
  have : GeometricallyConnected (pullback.fst g h) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      (IsPullback.of_hasPullback g h).flip hC.geometricallyConnected_of_commRing
  have : GeometricallyConnected (prodStr g h) :=
    GeometricallyConnected.comp (pullback.fst g h) g
  exact
    { smooth := inferInstance
      proper := inferInstance
      connectedFibres := (prodStr g h).isConnected_preimage_singleton
      hasGroupLaw := hB.hasGroupLaw.elim fun left =>
        hC.hasGroupLaw.map fun right => left.prod right }

end GoodReductionJacobian

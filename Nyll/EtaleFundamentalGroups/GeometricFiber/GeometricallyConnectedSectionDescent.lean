/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.SchemeTheory.FiniteEtale.ClopenFull
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ProperFlatHomotopySequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps

/-!
# Descending an actual finite etale section along connected fibres

Full faithfulness of pullback for a flat finitely presented morphism with
geometrically connected fibres descends an actual map into a finite etale
cover of the base. The construction preserves its equality with the
original map after composition, so it can be used on a chosen fibre
section in the homotopy sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- An actual section of a pulled-back finite etale cover descends along
a flat morphism locally of finite presentation with connected geometric fibres. -/
theorem exists_section_descent_of_flat_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyConnected f] [ConnectedSpace S]
    (T : FiniteEtale S) (a : X ⟶ T.left) (ha : a ≫ T.hom = f) :
    ∃ t : S ⟶ T.left, t ≫ T.hom = 𝟙 S ∧ f ≫ t = a := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace f f.isOpenMap
  obtain ⟨h⟩ := fullyFaithful_finiteEtaleBaseChange_of_geometricallyConnected f
    (X.algClosedPoint (Classical.arbitrary X))
  let F : (pullback f).FullyFaithful :=
    (equivStacks S).fullyFaithfulFunctor.comp (h.comp (equivStacks X).fullyFaithfulInverse)
  have : (pullback f).Full := F.full
  exact section_descent_of_pullback_full f T a ha

end AlgebraicGeometry.FiniteEtale

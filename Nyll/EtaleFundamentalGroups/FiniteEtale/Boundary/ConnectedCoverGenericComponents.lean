/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality

/-! # Geometrically integral generic boundary components after connected finite étale covers -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.CartierBoundary

attribute [local instance] uliftIntegerBaseIsDomain

namespace EtaleFundamentalGroups.CartierBoundary

/-- The geometric-integrality hypothesis after every connected finite étale
cover, including covers which are not Galois. -/
def HasGeometricallyIntegralGenericComponentsAfterCovers {X : Scheme.{u}}
    (D : X.EffectiveCartierDivisor) : Prop :=
  ∀ (Y : FiniteEtale X), ConnectedSpace Y.left →
    HasGeometricallyIntegralGenericComponents (D.val.comap Y.hom)

/-- The same comparison applies to every original connected finite étale cover. -/
theorem hasGeometricallyIntegralGenericComponentsAfterCovers_iff_original
    {X : Scheme.{0}} (D : X.EffectiveCartierDivisor) :
    HasGeometricallyIntegralGenericComponentsAfterCovers D ↔
      ∀ (Y : FiniteEtale X), ConnectedSpace Y.left →
        ∀ (Z : Set (D.val.comap Y.hom).subscheme)
          (hZ : Z ∈ irreducibleComponents (D.val.comap Y.hom).subscheme),
          GeometricallyIntegral
            (Scheme.Hom.fiberToSpecResidueField
              ((D.val.comap Y.hom).componentToBase (specZIsTerminal.from Y.left) Z hZ)
              (genericPoint (Spec (CommRingCat.of ℤ)))) := by
  unfold HasGeometricallyIntegralGenericComponentsAfterCovers
  apply forall_congr'
  intro Y
  apply forall_congr'
  intro _hY
  exact hasGeometricallyIntegralGenericComponents_iff_original (D.val.comap Y.hom)

end EtaleFundamentalGroups.CartierBoundary

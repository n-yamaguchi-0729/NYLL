/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverGenericComponents
public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents

/-!
# Arithmetic boundary conditions on connected finite étale covers

The condition combines regularity along the support, a normal-crossings point in residue
characteristic two on every component, and geometric integrality of the generic components
after every connected finite étale cover.
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace EtaleFundamentalGroups.CartierBoundary

/-- 支持上の正則性、各成分の標数 `2`
の normal-crossings 点、および全連結有限 étale 被覆後の一般成分の幾何的整性。 -/
def ConnectedCoverBoundaryCondition {X : Scheme.{u}} (D : X.EffectiveCartierDivisor) : Prop :=
  D.IsAmbientRegularAlongSupport ∧
    D.HasNormalCrossingPointOfResidueCharacteristicOnEachComponent 2 ∧
      HasGeometricallyIntegralGenericComponentsAfterCovers D

end EtaleFundamentalGroups.CartierBoundary

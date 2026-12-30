/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Restriction
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.Defs

/-!
# The finite étale criterion for K(π,1)

We use the criterion of Proposition 4.2(a) of
[Achinger, *Wild ramification and K(π,1) spaces*](https://doi.org/10.1007/s00222-017-0733-5).
This includes all finite locally constant abelian sheaves, including those
whose torsion order is divisible by the characteristic.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry.EtaleKPiOne Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- The étale `K(π,1)` condition in the form of Achinger, Proposition 4.2(a).
The first three conditions are (4.1). Every positive-degree class with
finite locally constant abelian coefficients must be killed by some
finite étale surjection, which may depend on the class. -/
def IsEtaleKPiOne (X : Scheme.{u}) : Prop :=
  CompactSpace X ∧ QuasiSeparatedSpace X ∧ Finite (_root_.ConnectedComponents X) ∧
    ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
      Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology F →
        ∀ (q : ℕ), 0 < q → ∀ x : Sheaf.H.{u + 1} F q, KilledByFiniteEtale x

end AlgebraicGeometry.Scheme

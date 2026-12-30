/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Affine
public import Nyll.EtaleCohomology.KPiOne.Comparison.NaturalMap

/-!
# The fundamental group comparison for affine schemes over a prime field

Achinger, Theorem 1.1 in the formulation of Definition 4.1. At every geometric
point the natural map from continuous cohomology of the fundamental group
with coefficients in the stalk to étale cohomology is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory Stacks.ConstantSheaf
open AlgebraicGeometry.EtaleKPiOne

universe u

namespace AlgebraicGeometry.Scheme

/-- **Achinger, Theorem 1.1** in the form of equation (4.2).
For every finite locally constant abelian sheaf `F` on a connected affine
`𝔽_p`-scheme, every geometric point `x` and every degree `q`, the natural
map `H^q(π₁(X,x), F_x) ⟶ H^q(X,F)` is an isomorphism. -/
theorem isIso_comparisonMap_of_affine_over_zmod (X : Scheme.{u}) [IsAffine X]
    [ConnectedSpace X] {p : ℕ} (hp : p.Prime) (f : X ⟶ Spec (.of (ULift.{u} (ZMod p))))
    (x : GeometricPoint X) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    [hF : IsFiniteLocallyConstant X.smallEtaleTopology F] (q : ℕ) :
    IsIso (comparisonMap x F q) := by
  have := isIso_comparison x (X.isEtaleKPiOne_of_affine_over_zmod hp f) q
  exact inferInstanceAs (IsIso ((comparison x q).app ⟨F, hF⟩))

end AlgebraicGeometry.Scheme

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverCondition
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverStability
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.SmoothGenericComponents
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FundamentalGroupIntegers
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.AbelianInvariance
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.FundamentalGroupInvariance
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.InertiaOrder
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PerfectKernel
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Quotient
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.ResidualRepresentationExtension

/-!
# Extension of solvable coverings across horizontal divisors over the integers

The numbering follows [Naganori Yamaguchi, arXiv:2610.02948v1](https://arxiv.org/abs/2610.02948v1).

## Formalized results

Unless indicated otherwise, the declarations are in `EtaleFundamentalGroups.CartierBoundary`.

* **Lemma 1.1.**
  `fundamentalGroupHom_surjective_ker_eq_strictInertiaClosure`.
* **Lemma 1.2.**
  `not_dvd_card_strictGenericImage_of_normalCrossings`.
* **Proposition 1.3.**
  `fundamentalGroupEquiv_of_normalCrossingsAtAllPrimes`.
* **Example 1.4(1), the assertion for `Spec ℤ`.**
  `AlgebraicGeometry.FiniteEtale.subsingleton_fundamentalGroup_specInt`.
* **Lemma 2.1.** `abelianizationEquiv_of_arithmeticBoundary`.
* **Definition 2.2.** `ConnectedCoverBoundaryCondition`.
* **Remark 2.3, generic fibers of reduced cover components.**
  `geometricallyIntegral_genericFiber_of_smooth_integer_cover_component`.
* **Remark 2.3, the application to boundary components.**
  `hasGeometricallyIntegralGenericComponentsAfterCovers_of_smooth`.
* **Lemma 2.4.**
  `isHorizontal_and_boundaryCondition_comapFiniteEtale`.
* **Theorem 2.5.**
  `boundaryKernel_topologicallyPerfect_and_prosolvableEquiv`.
* **Corollary 2.6.**
  `representationExtension_iff_residue_and_unique`.

## Remaining results

* The projective- and affine-space assertions in Example 1.4(1).
* Example 1.4(2)–(3) and Corollary 2.7.
-/

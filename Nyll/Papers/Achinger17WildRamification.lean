/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.AffineComparison

/-!
# Wild ramification and K(π,1) spaces

The numbering follows [Piotr Achinger,
Invent. Math. 210 (2017), 453–499](https://doi.org/10.1007/s00222-017-0733-5).

## Formalized result

* **Theorem 1.1** (p. 455). Every connected affine `𝔽_p`-scheme is an étale
  `K(π,1)` scheme. The result is available in two forms.

In the formulation of **Definition 4.1**, equation (4.2) (p. 474),
`AlgebraicGeometry.Scheme.isIso_comparisonMap_of_affine_over_zmod`
proves that the natural comparison
`H^q(π₁(X,x), F_x) ⟶ H^q(X,F)` is an isomorphism for every geometric
point `x`, finite locally constant abelian sheaf `F`, and degree `q`.

In the formulation of **Proposition 4.2(a)** (p. 475),
`AlgebraicGeometry.Scheme.isEtaleKPiOne_of_affine_over_zmod` proves
that each positive-degree class becomes zero on a finite étale
surjection. `AlgebraicGeometry.Scheme.isEtaleKPiOne_of_prime_eq_zero`
uses vanishing of the prime in the global sections in place of the
structure morphism.

## Proof

The proof takes a different route from the paper. After trivializing the
sheaf and approximating the affine scheme, it adjoins roots of monic
polynomials successively. Vanishing on the absolutely integrally closed
limit and continuity give a finite stage where the class vanishes. Gabber's
theorem for henselian pairs gives an étale neighbourhood for each step of
descent. A finite étale multisection in characteristic `p` then descends a
killing cover through that step.

The implication from the killing criterion to (4.2) is proved in
`AlgebraicGeometry.EtaleKPiOne.isIso_comparison`. Both cohomological
δ-functors on the category of finite local systems are universal.
The comparison is the unique morphism extending the identification
of invariants of the stalk with global sections in degree zero.
-/

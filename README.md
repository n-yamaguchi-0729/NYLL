# NYLL

[![Lean verification](https://github.com/n-yamaguchi-0729/NYLL/actions/workflows/libraries.yml/badge.svg?branch=main)](https://github.com/n-yamaguchi-0729/NYLL/actions/workflows/libraries.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-235E77)](lean-toolchain)
[![Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-4B6A54)](LICENSE)

[Mathematical guides](https://n-yamaguchi-0729.github.io/NYLL/) · [Browse all sources](https://n-yamaguchi-0729.github.io/NYLL/browse/) · [Further results in NYLL](https://n-yamaguchi-0729.github.io/NYLL/libraries/nyll/) · [Imports](Nyll/All.lean)

NYLL is a Lean 4 library for number theory and arithmetic geometry. A single
import brings together 18 areas, from profinite groups and class field theory
to moduli of curves and étale homotopy. The eight focused distributions below
each contain the source files needed by their own entry points.

This edition adds dedicated repositories for **étale cohomology** and **étale
homotopy**. It also extends the treatment of higher-dimensional reciprocity,
absolute reconstruction of curves and cohomological dimension.

## Eight standalone libraries

| Distribution | Scope | Selected Lean source |
| --- | --- | --- |
| [Pro-C groups](https://github.com/n-yamaguchi-0729/ProCGroups) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/pro-c-groups/) | Continuous cohomology, free pro-C constructions and strong completeness under a bound on Fitting height. | [Shapiro’s lemma](Nyll/GaloisCohomology/ClosedShapiro/ShapiroEquivalence.lean#L66) |
| [Class field theory](https://github.com/n-yamaguchi-0729/ClassFieldTheory) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/class-field-theory/) | Local and global reciprocity, higher-dimensional class field theory and the relation between norms and splitting. | [Kerz–Schmidt 8.1](Nyll/ClassFieldTheory/HigherDimensional/Mixed/MainTheorem.lean#L38) |
| [Anabelian geometry](https://github.com/n-yamaguchi-0729/AnabelianGeometry) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/anabelian-geometry/) | Reconstruction of fields and curves from Galois groups, full fundamental groups and solvable quotients. | [Absolute Isom](Nyll/AnabelianGeometry/GrothendieckConjecture/Absolute/FinitelyGeneratedFullIsom.lean#L84) |
| [Generalized Jacobians](https://github.com/n-yamaguchi-0729/GeneralizedJacobianVarieties) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/jacobian-varieties/) | Moduli for maps on open curves, Picard torsors, the Weil pairing and Frobenius on cohomology. | [Weil pairing](Nyll/JacobianVarieties/WeilPairing/PrimeToCharacteristicNondegeneracy.lean#L60) |
| [Jannsen–Wingberg presentations](https://github.com/n-yamaguchi-0729/JannsenWingberg) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/jannsen-wingberg/) | Tame and wild relations in a presentation of the absolute Galois group of a p-adic field for odd p. | [Presentation for odd p](Nyll/JannsenWingberg/Arithmetic/AbsoluteGaloisPresentation.lean#L133) |
| [Sawin’s totally real towers](https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/sawin-totally-real-towers/) | Totally real fields of unbounded degree with bounded root discriminant and a common infinite set of split primes. | [Sawin’s theorem](Nyll/SawinTotallyRealTowers/SawinTotallyRealTower.lean#L45) |
| [Étale cohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/etale-cohomology/) | Hard and weak Lefschetz, Poincaré duality, weights of Frobenius and Achinger’s K(π,1) theorem. | [Hard Lefschetz](Nyll/EtaleCohomology/Lefschetz/HardLefschetz.lean#L37) |
| [Étale homotopy](https://github.com/n-yamaguchi-0729/EtaleHomotopy) · [Guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/etale-homotopy/) | Étale topological types, hypercover descent and Friedlander’s criterion for weak equivalences. | [Friedlander 6.2](Nyll/EtaleHomotopy/Whitehead/Criterion.lean#L58) |

Each distribution shares the package name `Nyll`. Choose the complete NYLL repository when combining areas. Source counts overlap because several distributions use the same modules.

## Further results in NYLL

### [Algebraicity of the moduli stack of pointed curves](Nyll/ModuliOfCurves/Stacks/DeligneMumford.lean#L29)

For every genus g and number of markings n, the stack $\mathcal M_{g,n}$ is algebraic over Spec ℤ. The proof restricts the stack of curves to the smooth genus-g locus and adds the sections through an ordered configuration space.

Take g, n ≥ 0. The families are smooth and proper, with geometrically connected fibers of genus g and n ordered, pairwise disjoint sections. The big fppf site contains Spec ℤ. Algebraicity needs no stability inequality.

### [The Deligne–Mumford property in the stable range](Nyll/ModuliOfCurves/Stacks/DeligneMumford.lean#L36)

The smooth pointed moduli stack $\mathcal M_{g,n}$ over Spec ℤ is Deligne–Mumford when 2g − 2 + n > 0. The key step rules out nonzero infinitesimal automorphisms fixing all the marked points.

Use smooth proper curves with geometrically connected fibers of genus g and n ordered, pairwise disjoint sections on a big fppf site containing Spec ℤ. The inequality requires at least three markings in genus zero and one in genus one. This statement concerns the smooth locus.

### [Hilbert’s irreducibility theorem over the rationals](Nyll/GaloisCohomology/HilbertianFields/RationalNumbers/Hilbertian.lean#L24)

One rational tuple specializes every polynomial in the family to an irreducible polynomial over ℚ while avoiding the prescribed hypersurface. Equivalently, ℚ is Hilbertian.

Use finitely many parameters T and a finite family in ℚ[T][X]. Each member must be irreducible and separable in X over ℚ(T). The polynomial q in ℚ[T] specifying the excluded locus q = 0 must be nonzero.

### [Haran’s diamond theorem](Nyll/GaloisCohomology/HilbertianFields/Diamond/Theorem.lean#L101)

An intermediate field M of the compositum AB of two Galois extensions of a Hilbertian field K is Hilbertian if M lies in neither A nor B.

Take a Galois extension Ω/K containing A, B and M. Assume K is Hilbertian, both A/K and B/K are Galois, M ⊆ AB, M ⊈ A and M ⊈ B. The branches can be infinite and M/K need not be normal.

### [Nonabelian Chebotarev density over finite fields](Nyll/EtaleFundamentalGroups/Frobenius/Smooth.lean#L125)

Arithmetic Frobenius elements of finite-field-valued points are dense in the full étale fundamental group. In particular, their images meet every element of every finite continuous quotient when all choices of paths to the base point are allowed.

Let X be an integral scheme smooth over a finite field and fix a geometric point over a separably closed field. The dimension is arbitrary. The set includes positive powers of closed-point Frobenius elements. The conclusion is topological density, with no counting estimate.

## Use this library

The [toolchain](lean-toolchain) selects **Lean 4.37.0**. The
[manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) at `b19a33db3379` and [Stacks](https://github.com/n-yamaguchi-0729/Stacks/tree/eb0a4de82637b391b4d9847df34c25de628507db) at `eb0a4de82637`.
When combining several subject areas, depend on this repository alone.
All eight standalone distributions share its Lean package name.

Add this block to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "Nyll"
git = "https://github.com/n-yamaguchi-0729/NYLL.git"
rev = "main"
```

Run `lake update Nyll` in the consuming project and commit its generated
`lake-manifest.json` to keep the resolved revisions. For the entire
distribution use `import Nyll`. For a narrower import, choose the line
you need from these examples.

```lean
import Nyll.ClassFieldTheory.HigherDimensional
import Nyll.EtaleHomotopy.All
```

## Build and verification

Run these commands from the root of a checkout with the committed manifest.

```sh
lake exe cache get
lake --wfail build +Nyll
```

The first command fetches Mathlib’s cache. The second builds the `Nyll`
entry point and its imports with warnings treated as failures. This edition
contains **21,957 Lean source files** and depends on **30,801 Stacks modules**
through direct and transitive imports. These are source counts.

For verification, check the Lean build, the declaration audit, NanoDa and
Lean kernel replay in the [workflow](https://github.com/n-yamaguchi-0729/NYLL/actions/workflows/libraries.yml).
Inspect the run for the exact commit and the outcome of each stage.
The Lean declarations specify the statements and assumptions.
Their mathematical interpretation requires separate review.

## Authorship and license

[Naganori Yamaguchi](https://github.com/n-yamaguchi-0729) sets the mathematical goals and scope, directs development and maintains NYLL. OpenAI Codex wrote the original NYLL code under his direction.

<!-- nyll-publication:credits:begin -->
Original NYLL code and documentation are copyright © 2026 Naganori Yamaguchi and released under the [Apache License 2.0](LICENSE), except where a file specifies otherwise. See [NOTICE](NOTICE) for third-party credits. Upstream authors retain their rights. An absent copyright notice does not transfer ownership to NYLL.

The source history includes work from [Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem), earlier FLT contributors and Mathlib. The source maps in this distribution preserve the upstream notices and earlier attributions.

[pi1 attribution](Nyll/EtaleFundamentalGroups/Pi1/ATTRIBUTION.md) · [License](Nyll/EtaleFundamentalGroups/Pi1/LICENSE) · [Historical source manifest](Nyll/EtaleFundamentalGroups/Pi1/UPSTREAM.json)

The benchmark statements retain their source credits and license notices in the Lean files and in NOTICE.
<!-- nyll-publication:credits:end -->

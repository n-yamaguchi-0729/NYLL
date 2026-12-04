/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ArithmeticProjectiveLine.Coverings.PadicNormalCrossingsQuotient
public import Nyll.ArithmeticProjectiveLine.Coverings.SectionComplementQuotient
public import Nyll.ArithmeticProjectiveLine.Coverings.SevenSectionQuotient
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.FiniteSectionPadicStalk
public import Nyll.ArithmeticProjectiveLine.LocalGeometry.RationalSectionIntersectionLength
public import Nyll.ArithmeticProjectiveLine.NormalCrossings.SpecialFiberCriterion
public import Nyll.ArithmeticProjectiveLine.NormalCrossings.SquareTripleNormalCrossings
public import Nyll.ArithmeticProjectiveLine.Sections.IntegralSectionChart
public import Nyll.ArithmeticProjectiveLine.Sections.RationalSectionComplementGeometry
public import Nyll.ArithmeticProjectiveLine.SpecialFiber.DyadicTripleIntersection
public import Nyll.ArithmeticProjectiveLine.SpecialFiber.SpecialFiberIntersection
public import Nyll.ArithmeticProjectiveLine.SpecialFiber.SpecialFiberIntersectionLength

/-!
# On branched coverings of the projective line over the integers

The numbering follows [Ryoji Shimizu and Naganori Yamaguchi,
arXiv:2608.15057v1](https://arxiv.org/abs/2608.15057v1).
The declarations are in the namespace `ArithmeticProjectiveLine`.

## Formalized results

* **Observation 2.1.** The complement of finitely many rational sections of the
  integral projective line is smooth over `Spec ℤ` and has geometrically connected
  fibres (`rationalSectionFamily_complement_smooth` and
  `rationalSectionFamily_complement_geometricallyConnected`).
* **Lemma 2.3.** Two rational sections meet above a prime precisely when the prime
  divides their determinant (`specialFiber_intersection_nonempty_iff`). The local
  intersection length is the determinant valuation (`rationalSectionIntersection_length`
  and `rationalSectionIntersection_length_at_specialFiber_point`).
  `rationalSectionPadicDivisor_isNormalCrossings_iff_specialFiber_conditions` characterizes
  normal crossings by the number of sections through each closed point and the
  determinant valuations of meeting pairs.
* **Lemma 2.4.** If three distinct rational sections meet above two, two of them
  have determinant divisible by four (`exists_two_le_padicValInt_delta_of_three_sections`).
* **Proposition 2.5.** Failure of dyadic normal crossings gives a continuous
  surjection from the étale fundamental group of the integral complement to the
  cyclic group of order two at every geometric point
  (`exists_surjective_cyclicTwo_of_not_normalCrossings_at_two`).
* **Corollary 2.7.** Seven or more sections give a cyclic quotient of order two
  (`exists_surjective_cyclicTwo_of_seven_le_boundary_card`).
* **Example 2.8.** The boundary consisting of zero, `p²` and infinity has normal
  crossings at exactly the primes other than `p`
  (`squareTripleBoundary_isNormalCrossings_iff`).

## Remaining results

* **Theorem 2.6.** The geometric inertia inputs and the solvable-quotient criterion.
* **Corollary 2.7.** The case of at most two sections and the full equivalence with
  normal crossings.
* **Example 2.8.** The fundamental-group conclusion for odd `p`.
* **Section 3.** The quotient-exclusion results.
-/

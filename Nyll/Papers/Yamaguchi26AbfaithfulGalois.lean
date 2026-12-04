/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbFaithfulness
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.PrimeOrderCriteria
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.PrimeSetProperties
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.ElementarySplitCriterion
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FinitePrimePowerRoots
public import Nyll.ValuedFieldTheory.LocalField.Analytic.FiniteOrderAutomorphism
public import Nyll.ValuedFieldTheory.LocalField.Analytic.PrincipalUnitLogarithmImage
public import Nyll.GaloisCohomology.Kummer.PrimeDegreeCohomology
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.MixedCharacteristic
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.ResidueCharacteristicZero
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.HigherLocalFields
public import Nyll.ProCGroups.FiniteGroups.FaithfulAbelianExtension
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbelianSplitSolvableSlim
public import Nyll.GaloisCohomology.FormalHilbert90.Basic
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.PrimaryAbelianizationActions
public import Nyll.GaloisCohomology.FormalHilbert90.IntegralInvariants
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SigmaQuotientCentralizerCriterion
public import Nyll.GaloisCohomology.FormalHilbert90.SigmaQuotientSlimness
public import Nyll.GaloisCohomology.FormalHilbert90.FiniteStepSolvableQuotients
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.SolvableQuotients
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.TorallyKummerFaithful
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.SubpadicSolvableQuotients
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.FinitelyGeneratedSolvableQuotients
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.HigherLocalSolvableQuotients

/-!
# Ab-faithfulness of absolute Galois groups in number theory

The numbering follows [Naganori Yamaguchi, arXiv:2610.05634v1](https://arxiv.org/abs/2610.05634v1).

## Formalized results

* **Definition 1.1.** `ProCGroups.FiniteStepSolvableQuotients.IsSigmaAbFaithful` and
  `ProCGroups.FiniteStepSolvableQuotients.IsAbFaithful`.
* **Lemma 1.2.** `AbFaithfulness.sigmaAbFaithful_primeOrder_criteria`.
* **Remark 1.3.** `AbFaithfulness.sigmaAbFaithful_primeSet_properties`.
* **Proposition 2.1.**
  `ProCGroups.FiniteStepSolvableQuotients.isSigmaAbFaithful_singleton_of_elementarySplit_solutions`.
* **Lemma 3.1.** `ValuationTheory.DiscreteValuationField.DVF.finite_primePowerRoots`.
* **Lemma 3.3.** `AbFaithfulness.eq_one_of_isOfFinOrder_of_trivial_mod_prime`.
* **Lemma 3.4.** `AbFaithfulness.principalUnitLog_equivariant_and_image_properties`.
* **Proposition 3.5.** `AbFaithfulness.prime_degree_cohomology_of_mixedChar`,
  specialized to the underlying discrete valuation of a complete field.
* **Theorem 3.6.**
  `AbFaithfulness.abelianModPowerAction_faithful_and_isSigmaAbFaithful_of_mixedChar`.
* **Lemma 4.1.** `AbFaithfulness.residueZero_abFaithful_slim_iff_finitePrimePowerRoots`.
* **Theorem 4.2.** The second conclusion of
  [`AbFaithfulness.higher_local_field_roots_and_abFaithful`][higher-local].
* **Lemma 5.1.** `AbFaithfulness.faithful_abelian_extension_solvable_length`.
* **Proposition 5.2.** `AbFaithfulness.abelian_split_solvable_slim`.
* **Definition 6.1.** `AbFaithfulness.Orientation`,
  `AbFaithfulness.FormalHilbert90`, and
  `AbFaithfulness.RelativeFormalHilbert90`.
* **Lemma 6.2.** `AbFaithfulness.primaryFixedSubgroup_eq_bot_of_formalHilbert90`.
* **Lemma 6.3.** `AbFaithfulness.centralizer_le_image_of_isSigmaAbFaithful`.
* **Theorem 6.4.** `AbFaithfulness.sigmaQuotient_centerfree_and_slim_of_formalHilbert90`.
* **Corollary 6.5.** `AbFaithfulness.finiteStepSolvable_centerfree_and_slim_of_formalHilbert90`.
* **Corollary 6.6.** `AbFaithfulness.absoluteGalois_finiteStepSolvable_centerfree` and
  `AbFaithfulness.absoluteGalois_finiteStepSolvable_slim_of_cyclotomic_and_cyclic_extensions`.
* **Example 6.7(1).** `AbFaithfulness.torallyKummerFaithful_finiteStepSolvable_slim`.
* **Example 6.7(2).** `AbFaithfulness.subpadic_finiteStepSolvable_slim`.
* **Example 6.7(3).** `AbFaithfulness.higherLocalField_finiteStepSolvable_slim`.

* **Additional application.** `AbFaithfulness.finitelyGenerated_finiteStepSolvable_slim`.

## Remaining results

* Example 2.2, Lemma 6.8, and the general Hilbertian application.

[higher-local]: ../GaloisCohomology/FieldTheory/AbFaithfulness/HigherLocalFields.lean#L87
-/

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Localized.Basic
import StacksFrontier.RingTheory.Invariant.InertiaUnderLocalization

/-!
# Normalization inertia and localization

Localizing a normalization at a prime below `Q` does not change its inertia
subgroup.  This is the comparison needed to state the final one-point theorem
using the original normalization prime, while applying the existing
height-one cardinality theorem to the localized normalization.

Only the canonical generic action on integral closures is used.  In
particular, this file introduces no global action, algebra, or scalar-tower
instances and needs no finiteness, Galois, regularity, or height hypotheses.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe uA uK uL

variable {A : Type uA} {K : Type uK} {L : Type uL}
variable [CommRing A]
variable [Field K] [Field L]
variable [Algebra A K] [IsFractionRing A K]
variable [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- Inertia at a normalization prime is unchanged after localizing the base
at any larger prime.  The contraction of `Q` need only be contained in the
localization prime; it need not equal it. -/
theorem normalizationInertia_eq_localizedNormalizationInertia_of_under_le
    (P : Ideal A) [P.IsPrime]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    (hQP : Q.under A ≤ P) :
    Q.toAddSubgroup.inertia Gal(L/K) =
      localizedNormalizationInertia (K := K) (L := L) P Q := by
  let V := Localization.AtPrime P
  let B := integralClosure A L
  let : Algebra V K :=
    localizationAtPrimeToFractionFieldAlgebra (K := K) P
  let : Algebra V L :=
    localizationAtPrimeToExtensionAlgebra (K := K) (L := L) P
  let : IsScalarTower V K L :=
    localizationAtPrimeToFractionFieldToExtension_isScalarTower
      (K := K) (L := L) P
  let : IsScalarTower A V L :=
    localizationAtPrimeToExtension_isScalarTower (K := K) (L := L) P
  let : SMulCommClass Gal(L/K) V L :=
    localizationAtPrime_galois_smulCommClass (K := K) (L := L) P
  let Bp := integralClosure V L
  let := integralClosureLocalizationAlgebra (L := L) P
  let M := Algebra.algebraMapSubmonoid B P.primeCompl
  let : IsLocalization M Bp :=
    isLocalization_integralClosure_localizationAtPrime
      (K := K) (L := L) P
  let Qp := localizedNormalizationPrime (K := K) (L := L) P Q
  have hdisj : Disjoint (M : Set B) (Q : Set B) := by
    exact Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr hQP)
  have hunder : (Q.map (algebraMap B Bp)).under B = Q :=
    IsLocalization.under_map_of_isPrime_disjoint M Bp inferInstance hdisj
  have hmap_smul (sigma : Gal(L/K)) (b : B) :
      algebraMap B Bp (sigma • b) = sigma • algebraMap B Bp b := by
    apply Subtype.ext
    rfl
  -- Stacks Tag 0BTD applies to the extended ideal without a maximality hypothesis.
  change Q.inertia Gal(L/K) = Qp.inertia Gal(L/K)
  have contraction : Qp.comap (algebraMap B Bp) = Q := hunder
  exact (congrArg (fun I : Ideal B => I.inertia Gal(L/K)) contraction.symm).trans
    (Ideal.inertia_comap_of_isLocalization M hmap_smul Qp)

/-- Inertia at a normalization prime is unchanged after localizing the base
at its contraction.  Both sides use the canonical action obtained by
restricting the action of `Gal(L/K)` on `L` to the relevant integral closure.
-/
theorem normalizationInertia_eq_localizedNormalizationInertia
    (P : Ideal A) [P.IsPrime]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime] [Q.LiesOver P] :
    Q.toAddSubgroup.inertia Gal(L/K) =
      localizedNormalizationInertia (K := K) (L := L) P Q := by
  exact normalizationInertia_eq_localizedNormalizationInertia_of_under_le
    (K := K) (L := L) P Q (by rw [Q.over_def P])

end EtaleFundamentalGroups

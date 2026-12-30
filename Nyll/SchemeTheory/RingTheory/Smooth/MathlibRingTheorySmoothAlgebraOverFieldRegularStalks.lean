/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Unramified.Field

import StacksFrontier.RingTheory.Smooth.RegularRing
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Regular stalks over a regular base

Smooth ascent supplies regularity at every prime. Over a field, even
essentially finite type formally unramified algebras can be treated
globally by the structure of reduced Artinian rings.
-/

public section

open IsLocalRing

namespace SmoothFieldFiberRegularStalks

theorem regular_stalk_of_smooth (R A : Type*) [CommRing R] [IsRegularRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsRegularRing A := Algebra.isRegularRing_of_smooth R A
  exact IsRegularRing.isRegularLocalRing_localization p

theorem isRegularRing_of_isArtinianRing_of_isReduced
    (A : Type*) [CommRing A] [IsArtinianRing A] [IsReduced A] :
    IsRegularRing A := by
  apply isRegularRing_iff.mpr
  intro p hp
  let : Field (Localization.AtPrime p) :=
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p)).toField
  infer_instance

theorem regular_of_formallyUnramified (k A : Type*) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FormallyUnramified k A] [Algebra.EssFiniteType k A] :
    IsRegularRing A := by
  have : Module.Finite k A := Algebra.FormallyUnramified.finite_of_free k A
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field k A
  exact isRegularRing_of_isArtinianRing_of_isReduced A

theorem isRegularLocalRing_localization_atPrime_of_formallyUnramified
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FormallyUnramified k A] [Algebra.EssFiniteType k A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsRegularRing A := regular_of_formallyUnramified k A
  exact IsRegularRing.isRegularLocalRing_localization p

theorem isRegularLocalRing_localization_atPrime_of_etale
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) :=
  regular_stalk_of_smooth k A p

theorem isRegularRing_of_etale
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A] :
    IsRegularRing A :=
  Algebra.isRegularRing_of_smooth k A

theorem eps_ne_zero (K : Type*) [Field K] : (DualNumber.eps : DualNumber K) ≠ 0 :=
  fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h : (1 : K) = 0)

theorem nilradical_dualNumber_eq_span_eps (K : Type*) [Field K] :
    nilradical (DualNumber K) = Ideal.span {(DualNumber.eps : DualNumber K)} := by
  ext x
  rw [mem_nilradical, DualNumber.isNilpotent_iff_eps_dvd, Ideal.mem_span_singleton]

theorem ringKrullDim_dualNumber_eq_zero (K : Type*) [Field K] :
    ringKrullDim (DualNumber K) = 0 := by
  apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
  have h : nilradical (DualNumber K) = maximalIdeal (DualNumber K) :=
    (nilradical_dualNumber_eq_span_eps K).trans DualNumber.maximalIdeal_eq_span_singleton_eps.symm
  have : (nilradical (DualNumber K)).IsMaximal := h.symm ▸ maximalIdeal.isMaximal _
  exact Ring.KrullDimLE.of_isMaximal_nilradical _

theorem spanFinrank_maximalIdeal_dualNumber_eq_one (K : Type*) [Field K] :
    (maximalIdeal (DualNumber K)).spanFinrank = 1 := by
  simpa only [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.submodule_span_eq] using
    (Submodule.spanFinrank_singleton (R := DualNumber K) (eps_ne_zero K))

theorem not_isRegularLocalRing_dualNumber (K : Type*) [Field K] :
    ¬ IsRegularLocalRing (DualNumber K) := by
  intro reg
  have : IsDomain (DualNumber K) := IsRegularLocalRing.isDomain _
  exact eps_ne_zero K DualNumber.isNilpotent_eps.eq_zero

theorem isField_of_isRegularLocalRing_of_krullDimLE_zero
    (R : Type*) [CommRing R] [Ring.KrullDimLE 0 R] [IsRegularLocalRing R] :
    IsField R := by
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : IsArtinianRing R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing R

theorem not_isRegularLocalRing_localization_atPrime_dualNumber (K : Type*) [Field K] :
    ¬ IsRegularLocalRing (Localization.AtPrime (maximalIdeal (DualNumber K))) := by
  intro reg
  let D := DualNumber K
  have : IsLocalization.AtPrime D (maximalIdeal D) :=
    IsLocalization.of_le_isUnit fun _ hx => notMem_maximalIdeal.mp (Ideal.mem_primeCompl_iff.mp hx)
  exact not_isRegularLocalRing_dualNumber K (IsRegularLocalRing.of_ringEquiv
    (R := Localization.AtPrime (maximalIdeal D))
    (IsLocalization.algEquiv (maximalIdeal D).primeCompl
      (Localization.AtPrime (maximalIdeal D)) D).toRingEquiv)

theorem not_forall_regular_stalks_without_smooth :
    ¬ (∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (p : Ideal A) [p.IsPrime],
        IsRegularLocalRing (Localization.AtPrime p)) :=
  fun all => not_isRegularLocalRing_localization_atPrime_dualNumber ℚ
    (all ℚ (DualNumber ℚ) (maximalIdeal (DualNumber ℚ)))

end SmoothFieldFiberRegularStalks

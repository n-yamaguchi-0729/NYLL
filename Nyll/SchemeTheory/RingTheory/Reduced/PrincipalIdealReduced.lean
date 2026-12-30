/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociated
import StacksFrontier.RingTheory.Ideal.WeaklyAssociatedPrime.Separation
import StacksFrontier.RingTheory.Serre.Defs

/-! # Reduced principal ideal quotients -/

@[expose] public section

open IsLocalRing

private theorem quotient_reduced_of_associated_localizations {A : Type*} [CommRing
  A] [IsNoetherianRing A]
    (I : Ideal A)
    (h : ∀ (P : Ideal A) [P.IsPrime], P ∈ associatedPrimes A (A ⧸ I) →
      I.map (algebraMap A (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P)) :
    IsReduced (A ⧸ I) := by
  let Ass := {p : PrimeSpectrum A // ∃ m : A ⧸ I, p.asIdeal ∈ (A ∙ m).annihilator.minimalPrimes}
  let S (p : Ass) := Localization.AtPrime p.val.asIdeal
  let J (p : Ass) := I.map (algebraMap A (S p))
  let f (p : Ass) : A ⧸ I →ₐ[A] S p ⧸ J p :=
    Ideal.quotientMapₐ (J p) (Algebra.ofId A (S p)) Ideal.le_comap_map
  have localizes (p : Ass) : IsLocalizedModule.AtPrime p.val.asIdeal (f p).toLinearMap := by
    let T := p.val.asIdeal.primeCompl
    let g := Algebra.linearMap A (S p)
    let e : (S p ⧸ (I : Submodule A A).localized' (S p) T g) ≃ₗ[S p] (S p ⧸ J p) :=
      Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map (S p) T I)
    have hl : IsLocalizedModule T ((e.restrictScalars A).toLinearMap.comp
        ((I : Submodule A A).toLocalizedQuotient' (S p) T g)) :=
      IsLocalizedModule.of_linearEquiv T _ _
    convert hl using 1
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  have hinj := Module.injective_pi_localization_weaklyAssociatedPrimes
    (fun p : Ass ↦ (f p).toLinearMap)
  rw [isReduced_iff]
  intro z hz
  apply hinj
  ext p
  have hp : p.val.asIdeal ∈ associatedPrimes A (A ⧸ I) := by
    rw [associatedPrimes_eq_setOf_exists_mem_minimalPrimes_annihilator]
    exact p.property
  have : (J p).IsMaximal := by
    change (I.map (algebraMap A (S p))).IsMaximal
    rw [h _ hp]
    infer_instance
  have : IsDomain (S p ⧸ J p) := Ideal.Quotient.isDomain _
  simpa only [LinearMap.pi_apply, AlgHom.toLinearMap_apply, map_zero] using
    (isNilpotent_iff_eq_zero.mp (hz.map (f p)))

/-- A principal quotient is reduced when its localizations at the associated primes are fields. -/
theorem _root_.Ideal.isReduced_quotient_span_singleton_of_forall_mem_associatedPrimes
    {A : Type*} [CommRing A] [IsNoetherianRing A] (x : A)
    (h : ∀ (P : Ideal A) [P.IsPrime], P ∈ associatedPrimes A (A ⧸ Ideal.span {x}) →
      Ideal.map (algebraMap A (Localization.AtPrime P)) (Ideal.span {x}) =
        maximalIdeal (Localization.AtPrime P)) :
    IsReduced (A ⧸ Ideal.span {x}) :=
  quotient_reduced_of_associated_localizations _ h

/-- For a nonzero principal ideal of a normal domain, the minimal primes suffice. -/
theorem _root_.IsIntegrallyClosed.isReduced_quotient_span_singleton_of_forall_mem_minimalPrimes
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    {x : A} (hx : x ≠ 0)
    (h : ∀ (P : Ideal A) [P.IsPrime], P ∈ (Ideal.span {x}).minimalPrimes →
      Ideal.map (algebraMap A (Localization.AtPrime P)) (Ideal.span {x}) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P)) :
    IsReduced (A ⧸ Ideal.span {x}) := by
  apply quotient_reduced_of_associated_localizations
  intro P _ hP
  apply h P
  have hle : Ideal.span {x} ≤ P := by
    simpa only [Submodule.annihilator_top, Ideal.annihilator_quotient] using hP.annihilator_le
  have hheight := (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
    (FractionRing A)).1 x hx P hP |>.2
  exact Ideal.mem_minimalPrimes_of_height_le hle (hheight ▸
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx))

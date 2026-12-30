/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFiniteLocalizationAtPrimeQuasiFiniteAt
import StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.FiniteProduct

/-!
# Henselian Local Ring module Finite quotient span and exists pow mem of is Localization At
Prime of mem non Zero Divisors
-/

@[expose] public section

section ProofImplementation

namespace HenselianLocalRing

open _root_.IsLocalRing

theorem
 moduleFinite_quotient_span_and_exists_pow_mem_of_isLocalizationAtPrime_of_mem_nonZeroDivisors
    {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A] [HenselianLocalRing A]
    {B : Type*} [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    (𝔫 : Ideal B) [𝔫.IsPrime] (h𝔫 : 𝔫.comap (algebraMap A B) = maximalIdeal A)
    {S : Type*} [CommRing S] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    [IsLocalization.AtPrime S 𝔫] [Module.Flat A S]
    (h T : S) (hT : ¬IsUnit T)
    (_hreg : Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A S)) h ∈
      nonZeroDivisors (S ⧸ (maximalIdeal A).map (algebraMap A S)))
    (hfin : Module.Finite A (S ⧸ (Ideal.span ({h} : Set S) ⊔ (maximalIdeal A).map (algebraMap A
      S)))) :
    Module.Finite A (S ⧸ Ideal.span ({h} : Set S)) ∧
      ∃ k : ℕ, (Ideal.Quotient.mk (Ideal.span ({h} : Set S)) T) ^ k ∈
        (maximalIdeal A).map (algebraMap A (S ⧸ Ideal.span ({h} : Set S))) := by
  let I : Ideal S := Ideal.span {h}
  let Q := S ⧸ I
  let J := (maximalIdeal A).map (algebraMap A Q)
  let F := Q ⧸ J
  let q := Ideal.Quotient.mk I
  let r := Ideal.Quotient.mk J
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S 𝔫
  have : Module.Finite A Q := by
    rcases subsingleton_or_nontrivial Q with hQ | hQ
    · let : Subsingleton Q := hQ
      let : Finite Q := Finite.of_subsingleton
      infer_instance
    · let : Nontrivial Q := hQ
      have : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
      have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
      have : IsLocalHom (algebraMap A S) := by
        apply ((IsLocalRing.local_hom_tfae (algebraMap A S)).out 1 5).mpr
        have hunder :
            (maximalIdeal S).comap (algebraMap B S) = 𝔫 :=
          IsLocalization.AtPrime.under_maximalIdeal S 𝔫
        rw [IsScalarTower.algebraMap_eq A B S, ← Ideal.comap_comap, hunder, h𝔫]
      have : IsLocalHom (algebraMap A Q) := by
        change IsLocalHom (q.comp (algebraMap A S))
        infer_instance
      have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S 𝔫.primeCompl
      have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A B S
      have : Algebra.EssFiniteType A Q :=
        Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ A I) Ideal.Quotient.mk_surjective
      exact HenselianLocalRing.moduleFinite_of_finite_closedFibre
        (Module.Finite.quotient_quotient_map I (maximalIdeal A) hfin)
  have : IsArtinianRing F := isArtinianRing_quotient_map_maximalIdeal (R := A) (S := Q)
  let f : S →+* F := r.comp q
  have : RingHomSurjective f :=
    ⟨Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective⟩
  have ht : T ∈ Ring.jacobson S :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal S).symm ▸ (mem_maximalIdeal T).mpr hT
  have hj : f T ∈ Ring.jacobson F := Ring.le_comap_jacobson f ht
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson F
  refine ⟨inferInstance, n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change r (q T ^ n) = 0
  rw [map_pow]
  have hpow := Ideal.pow_mem_pow hj n
  rw [hn] at hpow
  exact hpow

end HenselianLocalRing
end ProofImplementation

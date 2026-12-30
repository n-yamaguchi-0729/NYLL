/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import StacksFrontier.RingTheory.Henselian.Criteria
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.FiniteModules
public import Nyll.SchemeTheory.RingTheory.Henselian.CompleteOrthogonalIdempotentsLocalRingQuotient
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFiniteLocalizationAtPrimeModuleFinite

/-! Localizations of finite algebras with bijective maps on maximal spectra. -/

@[expose] public section

open HenselianLocalRing

open IsLocalRing

/-- A finite algebra over a complete Noetherian local ring is the product of
its maximal-ideal localizations, which are finite and complete over the base. -/
theorem Algebra.finite_maximalSpectrum_and_bijective_localization_of_module_finite
    {𝒪 : Type} [CommRing 𝒪] [IsLocalRing 𝒪] [IsNoetherianRing 𝒪]
    [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    (A : Type) [CommRing A] [Algebra 𝒪 A] [Module.Finite 𝒪 A] :
    Finite (MaximalSpectrum A) ∧
    Function.Bijective
      (RingHom.pi fun I : MaximalSpectrum A =>
        algebraMap A (Localization.AtPrime I.asIdeal)) ∧
    (∀ I : MaximalSpectrum A, Module.Finite 𝒪 (Localization.AtPrime I.asIdeal)) ∧
    (∀ I : MaximalSpectrum A,
      IsAdicComplete (maximalIdeal (Localization.AtPrime I.asIdeal))
        (Localization.AtPrime I.asIdeal)) := by
  let : HenselianLocalRing 𝒪 := henselianLocalRing_of_isAdicComplete_maximalIdeal 𝒪
  obtain ⟨hFintype, e, he, hnot, hmem, hlocal⟩ :=
    exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite
      (R := 𝒪) (S := A)
  let : Fintype (MaximalSpectrum A) := hFintype
  let I (p : MaximalSpectrum A) : Ideal A := Ideal.span {1 - e p}
  let Q (p : MaximalSpectrum A) := A ⧸ I p
  let ψ (p : MaximalSpectrum A) : Q p ≃ₐ[A] Localization.AtPrime p.asIdeal := by
    let : IsLocalRing (Q p) := hlocal p
    let mk : A →+* Q p := Ideal.Quotient.mk (I p)
    let m : MaximalSpectrum A := ⟨(maximalIdeal (Q p)).comap mk,
      Ideal.comap_isMaximal_of_surjective mk Ideal.Quotient.mk_surjective⟩
    have hmp : m = p := by
      by_contra hne
      have hc : 1 - e p ∈ m.asIdeal := by
        change mk (1 - e p) ∈ maximalIdeal (Q p)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
        exact Ideal.zero_mem _
      have hone : (1 : A) ∈ m.asIdeal := by
        simpa only [sub_add_cancel] using m.asIdeal.add_mem hc (hmem p m (Ne.symm hne))
      exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
    let : IsLocalization.Away (e p) (Q p) :=
      IsLocalization.Away.quotient_of_isIdempotentElem (he.idem p)
    let : IsLocalization p.asIdeal.primeCompl (Q p) := by
      refine IsLocalization.of_le (M := Submonoid.powers (e p)) p.asIdeal.primeCompl
        (Submonoid.powers_le.mpr (hnot p)) ?_
      intro s hs
      by_contra h
      exact hs (hmp ▸ (show s ∈ m.asIdeal from (mem_maximalIdeal _).mpr h))
    exact IsLocalization.algEquiv p.asIdeal.primeCompl _ _
  let E : A ≃+* ∀ p : MaximalSpectrum A, Localization.AtPrime p.asIdeal :=
    (RingEquiv.ofBijective (RingHom.pi fun p => Ideal.Quotient.mk (I p)) he.bijective_pi).trans
      (RingEquiv.piCongrRight fun p => (ψ p).toRingEquiv)
  have hE : ⇑E = ⇑(RingHom.pi fun p : MaximalSpectrum A =>
      algebraMap A (Localization.AtPrime p.asIdeal)) := by
    funext a p
    change ψ p (Ideal.Quotient.mk (I p) a) = algebraMap A (Localization.AtPrime p.asIdeal) a
    rw [← Ideal.Quotient.algebraMap_eq, AlgEquiv.commutes]
  have hfinite (p : MaximalSpectrum A) : Module.Finite 𝒪 (Localization.AtPrime p.asIdeal) := by
    let : p.asIdeal.IsMaximal := p.isMaximal
    exact HenselianLocalRing.moduleFinite_localizationAtPrime_of_moduleFinite p.asIdeal
  refine ⟨inferInstance, hE ▸ E.bijective, hfinite, fun p => ?_⟩
  let B := Localization.AtPrime p.asIdeal
  let : Module.Finite 𝒪 B := hfinite p
  have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝒪) (maximalIdeal B)
  let : IsLocalHom (algebraMap 𝒪 B) :=
    ((IsLocalRing.local_hom_tfae (algebraMap 𝒪 B)).out 1 5).mpr (eq_maximalIdeal hm)
  exact IsLocalRing.isAdicComplete_of_module_finite (𝒪 := 𝒪) (T := B)

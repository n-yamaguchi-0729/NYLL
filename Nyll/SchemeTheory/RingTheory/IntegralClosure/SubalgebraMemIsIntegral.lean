/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Polynomial.IsIntegral
import StacksFrontier.RingTheory.IntegrallyClosed.Defs

/-!
# Integral closure of subalgebras
-/

@[expose] public section

theorem
  Subalgebra.mem_of_isIntegral_of_fg_of_forall_isPrincipal_maximalIdeal_localization_atPrime
    {κ : Type*} [Field κ] {E : Type*} [Field E] [Algebra κ E]
    (M : Subalgebra κ E) (hfg : M.FG)
    (hfrac : ∀ u : E, ∃ d ∈ M, d ≠ 0 ∧ u * d ∈ M)
    (hprin : ∀ (𝔪 : Ideal M) [𝔪.IsMaximal],
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)).IsPrincipal)
    (u : E) (hu : IsIntegral M u) : u ∈ M := by
  let : Algebra.FiniteType κ M := (Subalgebra.fg_iff_finiteType M).mp hfg
  let : IsNoetherianRing M := Algebra.FiniteType.isNoetherianRing κ M
  let : IsFractionRing M E := IsFractionRing.of_field M E fun z ↦ by
    obtain ⟨d, hd, hdz, hprod⟩ := hfrac z
    exact ⟨⟨z * d, hprod⟩, ⟨d, hd⟩, (eq_div_iff hdz).mpr rfl⟩
  have hlocal (p : Ideal M) [p.IsMaximal] : IsIntegrallyClosed (Localization.AtPrime p) := by
    let : IsPrincipalIdealRing (Localization.AtPrime p) :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime p)).out 5 1).mp
        (hprin p)
    infer_instance
  let e := FractionRing.algEquiv M E
  have hx : IsIntegral M (e.symm u) := hu.map e.symm.toAlgHom
  obtain ⟨m, hm⟩ := exists_algebraMap_eq_of_isIntegral_of_forall_localization_maximal M hlocal _ hx
  have hmu : (m : E) = u := by simpa [e.commutes] using congrArg e hm
  exact hmu ▸ m.property

/-- Adjoining a single transcendental element to a field gives an integrally closed ring. -/
theorem Subalgebra.isIntegrallyClosed_adjoin_singleton_of_transcendental
    {L : Type*} [Field L] {F : Type*} [CommRing F] [IsDomain F] [Algebra L F]
    (x : F) (hxL : Transcendental L x) :
    IsIntegrallyClosed (Algebra.adjoin L ({x} : Set F)) := by
  let e := Polynomial.algEquivOfTranscendental L x hxL
  let : IsPrincipalIdealRing (Algebra.adjoin L ({x} : Set F)) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  infer_instance

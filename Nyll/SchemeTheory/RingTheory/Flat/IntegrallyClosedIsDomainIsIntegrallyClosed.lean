/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import Nyll.SchemeTheory.RingTheory.Descent.FaithfullyFlatNormality

/-! # Normal domains descend along flat local maps -/

@[expose] public section

universe u v

/-- A flat local map to an integrally closed domain is faithfully flat, so
injectivity transfers the domain property and faithful flatness transfers
integral closure. -/
theorem IsIntegrallyClosed.isDomain_and_isIntegrallyClosed_of_flat_of_isLocalHom
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsDomain S]
    [IsIntegrallyClosed S] (f : R →+* S) (hf : f.Flat) [IsLocalHom f] :
    IsDomain R ∧ IsIntegrallyClosed R := by
  let : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  have : IsLocalHom (algebraMap R S) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact ‹IsLocalHom f›
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hR : IsDomain R := (FaithfulSMul.algebraMap_injective R S).isDomain _
  exact ⟨hR, IsIntegrallyClosed.of_faithfullyFlat R S⟩

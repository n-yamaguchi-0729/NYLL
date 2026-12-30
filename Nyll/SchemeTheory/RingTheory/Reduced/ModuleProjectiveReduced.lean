/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.LocalRing.Module
public import StacksFrontier.RingTheory.Module.Projective.LocallyConstantRank

/-!
# Constant fibre rank over a reduced ring

The Stacks fibre criterion makes the module projective. Its localization at a
prime is a finite flat module over a local ring and therefore free.
-/

@[expose] public section

open scoped TensorProduct

universe u v

private theorem projective_of_fibreRank_const {R : Type u} [CommRing R] [IsReduced R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {e : ℕ} (h : ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = e) :
    Module.Projective R M :=
  (Module.projective_iff_isLocallyConstant_finrank_fiber R M).mpr
    (IsLocallyConstant.of_constant _ fun p q => (h p).trans (h q).symm)

/-- Constant fibre rank over a reduced ring gives freeness at each specified prime.
This local statement requires only finite generation. -/
theorem _root_.Module.free_localizedModule_of_isReduced_of_finrank_fiber_const
    {R : Type u} [CommRing R] [IsReduced R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {e : ℕ} (h : ∀ 𝔮 : PrimeSpectrum R,
      Module.finrank 𝔮.asIdeal.ResidueField (𝔮.asIdeal.ResidueField ⊗[R] M) = e)
    (𝔭 : PrimeSpectrum R) :
    Module.Free (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) := by
  have : Module.Projective R M := projective_of_fibreRank_const h
  have : Module.Projective (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) :=
    Module.projective_of_isLocalizedModule 𝔭.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M)
  have : Module.Flat (Localization.AtPrime 𝔭.asIdeal)
      (LocalizedModule 𝔭.asIdeal.primeCompl M) := Module.Flat.of_projective
  exact Module.free_of_flat_of_isLocalRing

theorem _root_.Module.projective_of_isReduced_of_finrank_fiber_const {R : Type u} [CommRing R]
    [IsReduced R] {M : Type v} [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    {e : ℕ} (h : ∀ 𝔭 : PrimeSpectrum R,
      Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] M) = e) :
    Module.Projective R M :=
  projective_of_fibreRank_const h

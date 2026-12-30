/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Henselian.QuasiFinite

/-! Finiteness after localization at a maximal ideal. -/

@[expose] public section

/-- The localization at a maximal ideal of a finite algebra over a henselian local
ring is finite over the base. -/
theorem HenselianLocalRing.moduleFinite_localizationAtPrime_of_moduleFinite
    {A : Type*} [CommRing A] [HenselianLocalRing A]
    {B : Type*} [CommRing B] [Algebra A B] [Module.Finite A B]
    (𝔫 : Ideal B) [𝔫.IsMaximal] : Module.Finite A (Localization.AtPrime 𝔫) := by
  let : 𝔫.LiesOver (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) 𝔫)).symm⟩
  exact ((HenselianLocalRing.henselianLocalRing_and_finite_of_finite_of_quasiFiniteAt
    A).2.2.2 B inferInstance inferInstance 𝔫 (Localization.AtPrime 𝔫)).2

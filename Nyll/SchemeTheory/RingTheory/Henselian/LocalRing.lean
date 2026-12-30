/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Henselian.IntegralDomain

/-! # Finite domains over henselian local rings -/

@[expose] public section

universe u v

/-- A module-finite domain over a henselian local ring is local by Stacks
Tag 092X, since the algebra map is integral. -/
theorem HenselianLocalRing.isLocalRing_of_isDomain_of_moduleFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] : IsLocalRing S := by
  obtain ⟨hS, _, _⟩ := RingHom.exists_henselianLocalRing_of_isIntegral_of_isDomain
    (algebraMap R S) (Algebra.IsIntegral.isIntegral (R := R) (A := S))
  exact hS.toIsLocalRing

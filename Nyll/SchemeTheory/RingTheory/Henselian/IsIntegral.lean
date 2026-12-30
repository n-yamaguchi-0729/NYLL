/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Henselian.StrictHenselization.BaseChange

/-! # Henselian local rings under integral extension -/

@[expose] public section

universe u v

/-- A local algebra integral over a henselian local ring is henselian. -/
theorem HenselianLocalRing.of_isIntegral_of_isLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    HenselianLocalRing S :=
  HenselianLocalRing.of_isIntegral (A := R)

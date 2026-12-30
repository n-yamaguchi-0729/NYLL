/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Henselian.FiniteType.Basic.ProductOfLocalRings
public import StacksFrontier.RingTheory.Idempotents.Lifting
public import StacksFrontier.RingTheory.Ideal.JacobsonIntegral
import Nyll.SchemeTheory.RingTheory.Henselian.HenselianIdempotents

/-! Uniqueness of idempotent lifts. -/

@[expose] public section

universe u v

/-- Every idempotent in the closed fibre of a finite algebra over a henselian
local ring lifts to a unique idempotent of the algebra. -/
theorem HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S]
    (ē : S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) (hē : IsIdempotentElem ē) :
    ∃! e : S, IsIdempotentElem e ∧
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) e = ē := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ē
  obtain ⟨e, he, hmk⟩ :=
    Algebra.exists_idempotent_lift_of_isIntegral (IsLocalRing.maximalIdeal R) a (ha.symm ▸ hē)
  have hq : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) e = ē :=
    hmk.trans ha
  refine ⟨e, ⟨he, hq⟩, ?_⟩
  rintro b ⟨hb, hqb⟩
  exact hb.eq_of_sub_mem_jacobson he
    (map_maximalIdeal_le_jacobson R S (Ideal.Quotient.eq.mp (hqb.trans hq.symm)))

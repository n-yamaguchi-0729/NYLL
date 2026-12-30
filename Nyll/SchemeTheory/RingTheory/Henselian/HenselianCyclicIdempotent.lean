/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Idempotents.CyclicIdempotentAnnihilator
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.Henselian.Pair.Operations

/-!
# Lifting a cyclic quotient idempotent over a Henselian pair

Stacks Tag 09XK extends the Henselian pair to the finite algebra along the
extended ideal. The idempotent criterion in Stacks Tag 09XI lifts the quotient
idempotent.
-/

@[expose] public section

universe u v

namespace Algebra

/-- A quotient idempotent whose factor is cyclic over the base lifts to an
idempotent in a finite algebra over a Henselian pair. -/
theorem exists_idempotent_lift_of_cyclic_quotient
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (I : Ideal R) [HenselianRing R I] (b : B)
    (hb : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap R B)) b)) :
    (hcyc : ∀ x : B ⧸ I.map (algebraMap R B), ∃ r : R,
      Ideal.Quotient.mk (I.map (algebraMap R B)) b * x =
        r • Ideal.Quotient.mk (I.map (algebraMap R B)) b) →
    ∃ e : B, IsIdempotentElem e ∧
      Ideal.Quotient.mk (I.map (algebraMap R B)) e =
        Ideal.Quotient.mk (I.map (algebraMap R B)) b := fun _ => by
  let J : Ideal B := I.map (algebraMap R B)
  have hJ : HenselianPair B J :=
    henselianPair_map_of_isIntegral I (henselianPair_of_henselianRing R I)
  have hbij : InducesBijectionOnIdempotents J := by
    have H := ((henselianPair_tfae_exists.{v, v} B J).out 1 3).mp hJ
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using H B
  obtain ⟨e, he⟩ := hbij.2 ⟨Ideal.Quotient.mk J b, hb⟩
  exact ⟨e.val, e.property, congrArg Subtype.val he⟩

end Algebra

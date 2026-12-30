/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianCyclicIdempotent
public import Nyll.SchemeTheory.RingTheory.Idempotents.IdempotentLocalizationCyclicity
public import Nyll.SchemeTheory.RingTheory.Idempotents.IntegralLocalizationIdempotentModel
public import Nyll.SchemeTheory.RingTheory.QuotientBaseChange
import StacksFrontier.RingTheory.Henselian.Pair.Operations

/-!
# Cyclic quotient idempotents in integral algebras over a Henselian pair

The integral-algebra lifting theorem from Stacks Tags 09XK and 09XI applies
directly to the quotient idempotent.
-/

@[expose] public section

universe u v

namespace Algebra

/-- A cyclic quotient idempotent in an integral algebra lifts whenever its
principal localization is of finite type over the base. -/
theorem exists_idempotent_lift_of_integral_of_cyclic_quotient
    {R : Type u} {C : Type v} [CommRing R] [CommRing C] [Algebra R C]
    [Algebra.IsIntegral R C] (I : Ideal R) [HenselianRing R I] (b : C)
    [Algebra.FiniteType R (Localization.Away b)]
    (hb : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap R C)) b))
    : (hcyc : ∀ x : C ⧸ I.map (algebraMap R C), ∃ r : R,
      Ideal.Quotient.mk (I.map (algebraMap R C)) b * x =
        r • Ideal.Quotient.mk (I.map (algebraMap R C)) b) →
    ∃ e : C, IsIdempotentElem e ∧
      Ideal.Quotient.mk (I.map (algebraMap R C)) e =
        Ideal.Quotient.mk (I.map (algebraMap R C)) b := fun _ => by
  let J : Ideal C := I.map (algebraMap R C)
  have hJ : HenselianPair C J :=
    henselianPair_map_of_isIntegral I (henselianPair_of_henselianRing R I)
  have hbij : InducesBijectionOnIdempotents J := by
    have crit := (henselianPair_tfae_exists.{v, v} C J).out 1 4
    simpa only [Algebra.algebraMap_self, Ideal.map_id] using crit.mp hJ C
  obtain ⟨e, he⟩ := hbij.2 ⟨Ideal.Quotient.mk J b, hb⟩
  exact ⟨e.val, e.property, congrArg Subtype.val he⟩

end Algebra

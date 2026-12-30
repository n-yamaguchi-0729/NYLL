/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.EtaleSection
public import Nyll.SchemeTheory.FiniteEtale.Algebra.IdempotentFactor
public import Nyll.SchemeTheory.FiniteEtale.Algebra.JacobsonSection
public import Nyll.SchemeTheory.Normalization.QuotientFiniteFactor
public import Nyll.SchemeTheory.RingTheory.Idempotents.CyclicIdempotentFactor
public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianIdempotents
public import Nyll.SchemeTheory.RingTheory.Idempotents.JacobsonIdempotentFactor
public import Nyll.SchemeTheory.RingTheory.IntegralClosure.JacobsonIntegral
public import Nyll.SchemeTheory.RingTheory.Idempotents.LocalizationIdempotentFactor
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Nyll.SchemeTheory.RingTheory.QuotientBaseChange
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Algebra
import StacksFrontier.RingTheory.Henselian.Pair.Operations

/-!
# Étale sections after integral extension of a Henselian pair

Stacks Tag 09XK extends the Henselian pair to the integral algebra along
the extended ideal. The lifting theorem in Tag 0H74 then lifts the étale
section, using smoothness of the same étale algebra.
-/

@[expose] public section

universe u

namespace Algebra

namespace Etale

/-- Étale sections lift after any integral extension of a Henselian pair.
The integral extension need not be finite, local, or complete. -/
theorem exists_lift_section_of_isIntegral_henselian_base
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra.IsIntegral R B] [Algebra B D] [Algebra.Etale B D]
    (I : Ideal R) [HenselianRing R I]
    (σ : D →ₐ[B] B ⧸ I.map (algebraMap R B)) :
    ∃ τ : D →ₐ[B] B,
      (Ideal.Quotient.mkₐ B (I.map (algebraMap R B))).comp τ = σ :=
  exists_lift_of_smooth_of_henselianPair (I.map (algebraMap R B))
    (henselianPair_map_of_isIntegral (B := B) I (henselianPair_of_henselianRing R I)) σ

end Etale
end Algebra

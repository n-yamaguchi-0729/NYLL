/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent

/-! # Faithfully flat descent of integral closure -/

@[expose] public section

/-- An integral domain is integrally closed if it has a faithfully flat
integrally closed domain extension. Apply Stacks Tag 033G at the maximal
ideals and recover the global statement by localization. -/
theorem IsIntegrallyClosed.of_faithfullyFlat (A B : Type*)
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.FaithfullyFlat A B] [IsIntegrallyClosed B] : IsIntegrallyClosed A := by
  have hB (q : Ideal B) [q.IsPrime] :
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
    ⟨inferInstance, isIntegrallyClosed_of_isLocalization (Localization.AtPrime q)
      q.primeCompl q.primeCompl_le_nonZeroDivisors⟩
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  have : p.IsPrime := hp.isPrime
  exact (isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat (R := A) (S := B) hB p).2

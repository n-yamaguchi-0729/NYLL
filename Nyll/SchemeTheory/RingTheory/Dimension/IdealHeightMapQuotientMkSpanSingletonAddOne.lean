/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.RingTheory.CohenMacaulay.SliceDimensionDrop
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient

/-! # The height of a prime after quotienting by one element -/

@[expose] public section

universe u

/-- Quotienting by an element of a prime drops its height by one if the element avoids every
minimal prime contained in that prime. -/
theorem Ideal.height_map_quotientMk_span_singleton_add_one
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] {x : R} (hx : x ∈ p)
    (hxmin : ∀ q ∈ minimalPrimes R, q ≤ p → x ∉ q) :
    (p.map (Ideal.Quotient.mk (Ideal.span {x}))).height + 1 = p.height := by
  let S := Localization.AtPrime p
  let J : Ideal R := Ideal.span {x}
  let q : Ideal (R ⧸ J) := p.map (Ideal.Quotient.mk J)
  have hJ : J ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr hx
  have : q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJ
  have hq : q.comap (Ideal.Quotient.mk J) = p :=
    (Ideal.comap_map_quotientMk J p).trans (sup_eq_right.mpr hJ)
  have : IsLocalization.AtPrime (S ⧸ J.map (algebraMap R S)) q :=
    isLocalization_atPrime_quotient p S J q hq
  have hLocal : ringKrullDim (S ⧸ Ideal.span {algebraMap R S x}) + 1 = ringKrullDim S := by
    apply ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p x).mpr hx
    · intro Q hQ
      have hUnder : Q.under R ≤ p :=
        (IsLocalization.AtPrime.orderIsoOfPrime S p ⟨Q, hQ.isPrime⟩).property.2
      refine hxmin (Q.under R) ?_ hUnder
      rw [← Set.mem_preimage, ← IsLocalization.minimalPrimes_map p.primeCompl S, Ideal.map_bot]
      exact hQ
  have hSpan : J.map (algebraMap R S) = Ideal.span {algebraMap R S x} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← hSpan, IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height p] at hLocal
  exact WithBot.coe_injective (by simpa only [WithBot.coe_add, WithBot.coe_one] using hLocal)

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.KrullDimension.Regular
import StacksFrontier.RingTheory.CohenMacaulay.SliceDimensionDrop

/-!
# Dimension drop for a principal quotient of a local Noetherian ring

An element in the maximal ideal that avoids every minimal prime lowers the dimension by one.
The same element and the actual quotient by its principal ideal are used throughout.
-/

@[expose] public section

universe u

open RingTheory
open scoped Pointwise

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The self-module quotient by an element avoiding all minimal primes drops dimension by one. -/
theorem ringKrullDim_quotSMulTop_add_one_of_forall_minimalPrimes_notMem
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R := by
  have hspan : x • (⊤ : Ideal R) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  change ringKrullDim (R ⧸ x • (⊤ : Ideal R)) + 1 = ringKrullDim R
  rw [hspan]
  exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes hx hxmin

/-- The actual principal-ideal quotient has dimension one less under minimal-prime avoidance. -/
theorem ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes hx hxmin

end IsLocalRing

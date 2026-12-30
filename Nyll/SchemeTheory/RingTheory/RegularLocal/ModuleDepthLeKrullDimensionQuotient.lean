/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import StacksFrontier.RingTheory.Depth.Criteria
import StacksFrontier.RingTheory.Serre.Defs

/-! # Bounding local depth at associated primes -/

@[expose] public section

theorem Module.localDepth_le_ringKrullDim_quotient_of_mem_associatedPrimes
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    (Module.localDepth R M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  rw [Module.localDepth_eq_depth]
  exact Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes hp

open IsLocalRing in
/-- A finite module has local depth zero exactly when the maximal ideal is associated. -/
theorem Module.localDepth_eq_zero_iff_maximalIdeal_mem_associatedPrimes
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.localDepth R M = 0 ↔ maximalIdeal R ∈ associatedPrimes R M := by
  rw [Module.localDepth_eq_depth]
  exact Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes (S := R) (N := M)

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.Module
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
import StacksFrontier.RingTheory.Depth.Criteria

/-! # Local depth after quotienting by a regular scalar -/

@[expose] public section

open IsLocalRing in
theorem Module.depth_quotSMulTop_succ_eq
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    Module.localDepth R (QuotSMulTop x M) + 1 = Module.localDepth R M := by
  rw [Module.localDepth_eq_depth, Module.localDepth_eq_depth]
  exact (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal R) M).1 x hx hxreg

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeightsFromTraceGrowth

/-!
# Trace of a power as the sum over the roots after scalar extension
-/

@[expose] public section

/-- Over an algebraically closed extension the trace of a power is the power sum of the roots
of the characteristic polynomial, counted with multiplicity. -/
theorem LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow {L : Type*} [Field L] {V : Type*}
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] (E : Type*) [Field E] [Algebra L E]
    [IsAlgClosed E] (T : V →ₗ[L] V) (n : ℕ) :
    (((T.charpoly).map (algebraMap L E)).roots.map (fun z => z ^ n)).sum =
      algebraMap L E (LinearMap.trace L V (T ^ n)) := by
  calc
    _ = ((T.baseChange E).charpoly.roots.map (fun z => z ^ n)).sum := by
      rw [LinearMap.charpoly_baseChange]
    _ = LinearMap.trace E _ ((T.baseChange E) ^ n) :=
      (Stacks.EtaleCohomology.trace_pow_eq_sum_roots_pow (T.baseChange E) n).symm
    _ = _ := by rw [← LinearMap.baseChange_pow, LinearMap.trace_baseChange]

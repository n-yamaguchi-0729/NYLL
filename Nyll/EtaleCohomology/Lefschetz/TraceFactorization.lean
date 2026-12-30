/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Normalization of the trace on a divisor

A nonzero functional factoring through a space of dimension at most one
determines its trace uniquely. We use the given injection of that space
into the field to exhibit the normalization explicitly.
-/

public section

namespace EtaleCohomology.Lefschetz

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- Normalize the trace on `W` by any nonvanishing test class. -/
theorem exists_injective_trace_of_kernel
    (r : V →ₗ[K] W) (s : V →ₗ[K] K) (hs : s ≠ 0)
    (t : W →ₗ[K] K) (ht : Function.Injective t)
    (hk : ∀ x, r x = 0 → s x = 0) :
    ∃ u : W →ₗ[K] K, Function.Injective u ∧ ∀ x, s x = u (r x) := by
  obtain ⟨v, hv⟩ : ∃ v, s v ≠ 0 := by
    by_contra! h
    exact hs (LinearMap.ext h)
  have htv : t (r v) ≠ 0 :=
    fun h => hv (hk v (ht (h.trans (map_zero t).symm)))
  refine ⟨(s v / t (r v)) • t, ?_, ?_⟩
  · intro x y h
    exact ht (mul_left_cancel₀ (div_ne_zero hv htv) h)
  · intro x
    have h : r (t (r v) • x - t (r x) • v) = 0 := by
      apply ht
      rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, map_zero,
        smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    have he := hk _ h
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at he
    rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff htv,
      mul_comm (s x), he, mul_comm]

end EtaleCohomology.Lefschetz

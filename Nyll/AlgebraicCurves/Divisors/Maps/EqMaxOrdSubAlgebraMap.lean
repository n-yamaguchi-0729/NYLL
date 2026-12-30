/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-! # Divisors of the positive orders of a function -/

public section

namespace AlgebraicCurve

/-- The positive orders have finite support even with the order convention at zero. -/
theorem exists_divisor_eq_max_ord {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (f : F) :
    ∃ D : Divisor K F, ∀ v : Place K F, D v = max 0 (v.ord f) := by
  classical
  have finiteOrders := HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) f
  have supported (v : Place K F) (nz : max 0 (v.ord f) ≠ 0) : v ∈ finiteOrders.toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro zero
    exact nz (by rw [zero, max_self])
  exact ⟨Finsupp.onFinset finiteOrders.toFinset (fun v => max 0 (v.ord f)) supported,
    fun _ => Finsupp.onFinset_apply⟩

end AlgebraicCurve

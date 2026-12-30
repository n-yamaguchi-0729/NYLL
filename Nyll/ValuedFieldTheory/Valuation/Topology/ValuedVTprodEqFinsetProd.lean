/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.WithZeroTopology

/-!
# Infinite products with finite support in the value group
-/

@[expose] public section

namespace Valued

open scoped Topology WithZeroTopology

/-- Only the factors whose valuation differs from one contribute to the valuation of the product. -/
theorem v_tprod_eq_finsetProd_of_forall_not_mem_v_eq_one
    {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    {ι : Type*} (f : ι → K) (hf : Multipliable f)
    (S : Finset ι) (hS : ∀ i, i ∉ S → Valued.v (f i) = 1) :
    Valued.v (∏' i, f i) = ∏ i ∈ S, Valued.v (f i) := by
  let v : Valuation K Γ₀ := Valued.v
  have hprod : HasProd (fun i => v.restrict (f i)) (v.restrict (∏' i, f i)) :=
    hf.hasProd.map v.restrict (Valued.continuous_valuation (K := K) (Γ₀ := Γ₀))
  have hrest (i : ι) (hi : i ∉ S) : v.restrict (f i) = 1 := by
    rw [← map_one v.restrict, v.restrict_inj, map_one]
    exact hS i hi
  have hvalue := hprod.tprod_eq.symm.trans (tprod_eq_prod hrest)
  rw [← map_prod v.restrict] at hvalue
  rw [← map_prod v]
  exact v.restrict_inj.mp hvalue

end Valued

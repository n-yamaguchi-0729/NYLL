/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Tactic.Ring.RingNF

/-!
# First-order estimates for products in a valued field

Package the two values and their linearized difference together. The
estimate is stable under multiplication of the values and addition of the
linear terms, so the only analytic input is the estimate for a single factor.
-/

@[expose] public section

namespace Valued

section

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation K Γ) (s t : Γ)

private structure FirstOrder (x y d : K) : Prop where
  left : w (x - 1) ≤ s
  right : w (y - 1) ≤ s
  linear : w d ≤ t
  error : w (x - y - d) ≤ t * s

variable {w s t}

private theorem FirstOrder.mul {x y d u v e : K} (a : FirstOrder w s t x y d)
    (b : FirstOrder w s t u v e) (hs : s ≤ 1) :
    FirstOrder w s t (x * u) (y * v) (d + e) := by
  have unitBound {z : K} (hz : w (z - 1) ≤ s) : w z ≤ 1 := by
    simpa only [sub_add_cancel] using w.map_add_le (hz.trans hs) (map_one w).le
  have scale {z r : K} {m : Γ} (hz : w (z - 1) ≤ s) (hr : w r ≤ m) :
      w (z * r) ≤ m := by
    rw [map_mul]
    exact (mul_le_mul' (unitBound hz) hr).trans_eq (one_mul _)
  have close {z r : K} (hz : w (z - 1) ≤ s) (hr : w (r - 1) ≤ s) :
      w (z * r - 1) ≤ s := by
    rw [show z * r - 1 = z * (r - 1) + (z - 1) by ring]
    exact w.map_add_le (scale hz hr) hz
  refine ⟨close a.left b.left, close a.right b.right, w.map_add_le a.linear b.linear, ?_⟩
  rw [show x * u - y * v - (d + e) =
    x * (u - v - e) + v * (x - y - d) + e * (x - 1) + d * (v - 1) by ring]
  refine w.map_add_le (w.map_add_le (w.map_add_le
    (scale a.left b.error) (scale b.right a.error)) ?_) ?_
  · rw [map_mul]
    exact mul_le_mul' b.linear a.left
  · rw [map_mul]
    exact mul_le_mul' a.linear b.right

private theorem firstOrder_product {ι : Type*} {x y d : ι → K}
    (h : ∀ i, FirstOrder w s t (x i) (y i) (d i)) (hs : s ≤ 1) (I : Finset ι) :
    FirstOrder w s t (∏ i ∈ I, x i) (∏ i ∈ I, y i) (∑ i ∈ I, d i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty]
      constructor <;> simp only [sub_self, map_zero, zero_le]
  | @insert i I hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      exact (h i).mul ih hs

end

theorem v_prod_sub_one_sub_sum_sub_le_of_forall_v_sub_sub_mul_sub_le
    {K : Type} [Field K] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    {n r : ℕ} (F : Fin n → Fin r → K → K) (d : Fin n → Fin r → K)
    (hd : ∀ i j, Valued.v (d i j) ≤ 1)
    (hF0 : ∀ i j, F i j 0 = 1)
    (hF : ∀ (i : Fin n) (j : Fin r) (e e' : K) (s t : Γ₀), s < 1 → Valued.v e ≤ s → Valued.v e' ≤ s
      →
      Valued.v (e - e') ≤ t → Valued.v (F i j e - F i j e' - d i j * (e - e')) ≤ t * s) :
    (∀ j : Fin r, (∏ i, F i j ((0 : Fin n → K) i)) - 1 - ∑ i, d i j * (0 : Fin n → K) i = 0) ∧
    ∀ (ε ε' : Fin n → K) (s t : Γ₀), s < 1 → (∀ i, Valued.v (ε i) ≤ s) → (∀ i, Valued.v (ε' i) ≤ s)
      →
      (∀ i, Valued.v (ε i - ε' i) ≤ t) →
      ∀ j : Fin r, Valued.v (((∏ i, F i j (ε i)) - 1 - ∑ i, d i j * ε i) - ((∏ i, F i j (ε' i)) - 1
        - ∑ i, d i j * ε' i))
        ≤ t * s := by
  constructor
  · intro j
    simp only [Pi.zero_apply, hF0, Finset.prod_const_one, mul_zero,
      Finset.sum_const_zero, sub_self]
  intro ε ε' s t hs hε hε' hdiff j
  let w := (Valued.v : Valuation K Γ₀)
  have linear (i : Fin n) {a : K} {r : Γ₀} (ha : w a ≤ r) : w (d i j * a) ≤ r := by
    rw [map_mul]
    exact (mul_le_mul' (hd i j) ha).trans_eq (one_mul _)
  have close (i : Fin n) {a : K} (ha : w a ≤ s) : w (F i j a - 1) ≤ s := by
    have hzero : w (0 : K) ≤ s := by rw [map_zero]; exact zero_le
    have h := hF i j a 0 s s hs ha hzero (by rwa [sub_zero])
    rw [hF0, sub_zero] at h
    have hss : s * s ≤ s := (mul_le_mul' hs.le le_rfl).trans_eq (one_mul _)
    simpa only [sub_add_cancel] using w.map_add_le (h.trans hss) (linear i ha)
  have terms (i : Fin n) :
      FirstOrder w s t (F i j (ε i)) (F i j (ε' i)) (d i j * (ε i - ε' i)) :=
    ⟨close i (hε i), close i (hε' i), linear i (hdiff i),
      hF i j _ _ s t hs (hε i) (hε' i) (hdiff i)⟩
  have bound := (firstOrder_product terms hs.le Finset.univ).error
  simp only [mul_sub, Finset.sum_sub_distrib] at bound
  have expand (a b c d : K) : a - 1 - b - (c - 1 - d) = a - c - (b - d) := by ring
  rw [expand]
  exact bound

end Valued

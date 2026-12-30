/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Infinite products of perturbations of one

Compare finite products on the union of their index sets by filling missing
factors with ones. The integral tail is Cauchy by the nonarchimedean product
estimate. A constant finite product restores every omitted factor.
-/

@[expose] public section

namespace Valued

open Filter Topology

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

private theorem product_close (w : Valuation K Γ) (f g : ι → K)
    (hf : ∀ i, w (f i) ≤ 1) (hg : ∀ i, w (g i) ≤ 1)
    {r : Γ} (hr : 0 < r) (h : ∀ i, w (f i - g i) < r) (s : Finset ι) :
    w ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, sub_self, map_zero]
      exact hr
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have mul_bound {a b : K} (ha : w a ≤ 1) (hb : w b < r) : w (a * b) < r := by
        rw [map_mul]
        exact lt_of_le_of_lt ((mul_le_mul' ha le_rfl).trans_eq (one_mul _)) hb
      have hprod : w (∏ j ∈ s, g j) ≤ 1 := by
        rw [map_prod]
        exact Finset.prod_le_one (fun j _ ↦ hg j)
      have hsum := w.map_add_lt (mul_bound (hf i) ih) (mul_bound hprod (h i))
      have expand (a b c d : K) : a * (b - d) + d * (a - c) = a * b - c * d := by ring
      rwa [expand] at hsum

theorem multipliable_one_add_of_tendsto_cofinite_zero [hv : Valued K Γ] [CompleteSpace K]
    (f : ι → K) (hf : Tendsto f cofinite (𝓝 0)) :
    Multipliable (fun i ↦ 1 + f i) := by
  classical
  let w := hv.v.restrict
  have tail (r : hv.v.ValueGroup₀ˣ) : ∃ s : Finset ι, ∀ i ∉ s, w (f i) < r.val := by
    have h := hf ((Valued.hasBasis_nhds_zero K Γ).mem_of_mem (i := r) trivial)
    rw [mem_map, mem_cofinite] at h
    refine ⟨h.toFinset, fun i hi ↦ ?_⟩
    exact Classical.byContradiction fun hbad ↦ hi (h.mem_toFinset.mpr hbad)
  obtain ⟨D, hD⟩ := tail 1
  let g (s : Finset ι) (i : ι) := if i ∈ s ∧ i ∉ D then 1 + f i else 1
  have hg (s : Finset ι) (i : ι) : w (g s i) ≤ 1 := by
    unfold g
    split
    · rename_i hi
      exact w.map_add_le (map_one w).le (hD i hi.2).le
    · exact (map_one w).le
  let P (s : Finset ι) := ∏ i ∈ s, g s i
  have extendProd (s t : Finset ι) (h : s ⊆ t) : P s = ∏ i ∈ t, g s i :=
    Finset.prod_subset h (f := g s) (fun i _ hi ↦
      ite_eq_right (fun h : i ∈ s ∧ i ∉ D ↦ hi h.1))
  have hc : CauchySeq P := by
    rw [(Valued.hasBasis_uniformity K Γ).cauchySeq_iff]
    intro r _
    obtain ⟨N, hN⟩ := tail r
    refine ⟨N, fun s hs t ht ↦ ?_⟩
    change w (P t - P s) < r.val
    rw [extendProd t (s ∪ t) Finset.subset_union_right,
      extendProd s (s ∪ t) Finset.subset_union_left]
    refine product_close w _ _ (hg t) (hg s) r.zero_lt ?_ _
    intro i
    by_cases hi : i ∈ N
    · have h : g t i = g s i := by simp only [g, hs hi, ht hi]
      rw [h, sub_self, map_zero]
      exact r.zero_lt
    · unfold g
      split <;> split
      · rw [sub_self, map_zero]
        exact r.zero_lt
      · rw [add_sub_cancel_left]
        exact hN i hi
      · rw [Valuation.map_sub_swap, add_sub_cancel_left]
        exact hN i hi
      · rw [sub_self, map_zero]
        exact r.zero_lt
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  let d := ∏ i ∈ D, (1 + f i)
  refine ⟨d * x, ?_⟩
  apply ((tendsto_const_nhds (x := d)).mul hx).congr'
  filter_upwards [eventually_ge_atTop D] with s hs
  have hP : P s = ∏ i ∈ s \ D, (1 + f i) := by
    have hsub : s \ D ⊆ s := fun _ hi ↦ (Finset.mem_sdiff.mp hi).1
    refine (Finset.prod_subset hsub (f := g s) ?_).symm.trans ?_
    · intro i _ hnot
      exact ite_eq_right fun h ↦ hnot (Finset.mem_sdiff.mpr h)
    · exact Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_sdiff.mp hi)
  rw [hP, mul_comm]
  exact Finset.prod_sdiff hs

end Valued

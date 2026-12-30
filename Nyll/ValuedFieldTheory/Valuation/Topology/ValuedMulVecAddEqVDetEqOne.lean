/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Valued.ValuationTopology

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.MetricSpace.Contracting
import Nyll.ValuedFieldTheory.Valuation.Topology.ValuedIsClosedSubmodule

/-!
# Small nonlinear perturbations of integral invertible matrices

The adjugate descends to the valuation ring. On the closed sup-norm ball with
radius given by the largest coordinate of the target, the correction map is
a strict contraction. Banach's theorem supplies the solution.
-/

@[expose] public section

namespace Valued

open Matrix

section

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] [DecidableEq ι]

private theorem inverse_action_bound (w : Valuation K Γ) (A : Matrix ι ι K)
    (hA : ∀ i j, w (A i j) ≤ 1) (hd : w A.det = 1)
    (x : ι → K) {r : Γ} (hx : ∀ i, w (x i) ≤ r) (i : ι) :
    w ((A⁻¹ *ᵥ x) i) ≤ r := by
  let B : Matrix ι ι w.valuationSubring := Matrix.of fun i j ↦ ⟨A i j, hA i j⟩
  have hB : w.valuationSubring.subtype.mapMatrix B = A := rfl
  have hadj (j : ι) : w (A.adjugate i j) ≤ 1 := by
    rw [← hB, ← RingHom.map_adjugate]
    exact (B.adjugate i j).property
  change w (∑ j, A⁻¹ i j * x j) ≤ r
  apply w.map_sum_le
  intro j _
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', map_mul,
    map_mul, map_inv₀, hd, inv_one, one_mul]
  exact (mul_le_of_le_one_left' (hadj j)).trans (hx j)

omit [DecidableEq ι] [Fintype ι] in
private theorem fixed_on_box [Finite ι] [hv : Valued K Γ] [hv.v.RankOne] [CompleteSpace K]
    [Nonempty ι] (z : K) (hz : hv.v z < 1) (T : (ι → K) → ι → K)
    (hT : ∀ x, (∀ i, hv.v (x i) ≤ hv.v z) → ∀ i, hv.v (T x i) ≤ hv.v z)
    (hLip : ∀ x y, (∀ i, hv.v (x i) ≤ hv.v z) → (∀ i, hv.v (y i) ≤ hv.v z) →
      ∀ r, (∀ i, hv.v (x i - y i) ≤ r) → ∀ i, hv.v (T x i - T y i) ≤ r * hv.v z) :
    ∃ x, (∀ i, hv.v (x i) ≤ hv.v z) ∧ T x = x := by
  let := Fintype.ofFinite ι
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K Γ
  let S := Metric.closedBall (0 : ι → K) ‖z‖
  have box (x : ι → K) : x ∈ S ↔ ∀ i, hv.v (x i) ≤ hv.v z := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    exact forall_congr' fun i ↦ toNormedField.norm_le_iff
  have stable : Set.MapsTo T S S :=
    fun x hx ↦ (box _).mpr (hT x ((box x).mp hx))
  have hcon : ContractingWith ‖z‖₊ (stable.restrict T S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    · change ‖z‖ < (1 : ℝ)
      exact toNormedField.norm_lt_one_iff.mpr hz
    · obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
        (fun i ↦ hv.v (x.val i - y.val i)) Finset.univ_nonempty
      have h := hLip x.val y.val ((box _).mp x.property) ((box _).mp y.property)
        (hv.v (x.val j - y.val j))
        (fun i ↦ hj i (Finset.mem_univ i))
      change dist (T x.val) (T y.val) ≤ ‖z‖ * dist x.val y.val
      rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro i
      have hbound : hv.v ((T x.val - T y.val) i) ≤ hv.v (z * ((x.val - y.val) j)) := by
        rw [map_mul, mul_comm]
        exact h i
      apply (toNormedField.norm_le_iff.mpr hbound).trans
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg z)
  have hzero : (0 : ι → K) ∈ S := Metric.mem_closedBall_self (norm_nonneg z)
  obtain ⟨x, hx, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete stable hcon hzero (edist_ne_top _ _)
  exact ⟨x, (box x).mp hx, hfix⟩

end

theorem exists_mulVec_add_eq_of_v_det_eq_one
    {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]
      [CompleteSpace K]
    (hrk : ∀ x y : K, Valued.v x < 1 → y ≠ 0 → ∃ m : ℕ, Valued.v x ^ m ≤ Valued.v y)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : ∀ i j : Fin n, Valued.v (A i j) ≤ 1)
    (hdet : Valued.v A.det = 1)
    (R : (Fin n → K) → (Fin n → K)) (hR0 : R 0 = 0)
    (hR : ∀ (ε ε' : Fin n → K) (s t : Γ₀), s < 1 → (∀ j, Valued.v (ε j) ≤ s) → (∀ j, Valued.v (ε'
      j) ≤ s) →
      (∀ j, Valued.v (ε j - ε' j) ≤ t) → ∀ i, Valued.v (R ε i - R ε' i) ≤ t * s)
    (y : Fin n → K) (s : Γ₀) (hs : s < 1) (hy : ∀ i, Valued.v (y i) ≤ s) :
    ∃ ε : Fin n → K, (∀ i, Valued.v (ε i) ≤ s) ∧ A.mulVec ε + R ε = y := by
  by_cases hzero : y = 0
  · refine ⟨0, fun i ↦ ?_, ?_⟩
    · rw [Pi.zero_apply, map_zero]
      exact zero_le
    · rw [hR0, Matrix.mulVec_zero, add_zero, hzero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hzero
  have : Nonempty (Fin n) := ⟨k⟩
  have : hv.v.IsNontrivial := ⟨⟨y k, hv.v.ne_zero_iff.mpr hk, ((hy k).trans_lt hs).ne⟩⟩
  let : hv.v.RankOne := (hv.v.rankOne_of_small_powers hrk).some
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ hv.v (y i)) Finset.univ_nonempty
  have hj' := (hy j).trans_lt hs
  let T (x : Fin n → K) := A⁻¹ *ᵥ (y - R x)
  have step (a b : Fin n → K) (ha : ∀ i, hv.v (a i) ≤ hv.v (y j))
      (hb : ∀ i, hv.v (b i) ≤ hv.v (y j)) (r : Γ₀)
      (hab : ∀ i, hv.v (a i - b i) ≤ r) (i : Fin n) :
      hv.v (T a i - T b i) ≤ r * hv.v (y j) := by
    rw [← Pi.sub_apply, show T a - T b = A⁻¹ *ᵥ (R b - R a) by
      unfold T
      rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_left]]
    apply inverse_action_bound hv.v A hA hdet
    intro l
    rw [Pi.sub_apply, Valuation.map_sub_swap]
    exact hR a b _ _ hj' ha hb hab l
  have stable (x : Fin n → K) (hx : ∀ i, hv.v (x i) ≤ hv.v (y j)) (i : Fin n) :
      hv.v (T x i) ≤ hv.v (y j) := by
    have small := step x 0 hx (fun _ ↦ by rw [Pi.zero_apply, map_zero]; exact zero_le)
      (hv.v (y j)) (by simpa only [Pi.zero_apply, sub_zero] using hx) i
    have base : hv.v (T 0 i) ≤ hv.v (y j) := by
      unfold T
      rw [hR0, sub_zero]
      exact inverse_action_bound hv.v A hA hdet y (fun l ↦ hj l (Finset.mem_univ l)) i
    have h := hv.v.map_add_le (small.trans (mul_le_of_le_one_right' hj'.le)) base
    rwa [sub_add_cancel] at h
  obtain ⟨x, hx, hfix⟩ := fixed_on_box (y j) hj' T stable step
  refine ⟨x, fun i ↦ (hx i).trans (hy j), eq_sub_iff_add_eq.mp ?_⟩
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (hv.v.ne_zero_iff.mp (hdet.trans_ne one_ne_zero))
  calc
    A *ᵥ x = A *ᵥ T x := congrArg A.mulVec hfix.symm
    _ = y - R x := by
      unfold T
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]

end Valued

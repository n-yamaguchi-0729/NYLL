/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Avoiding a point by small perturbations

Approximate a continuous map from a compact metric space to a finite
real coordinate space by Lipschitz maps. When the target dimension
exceeds the Hausdorff dimension of the domain, a small translation
then gives a map missing the origin. The same displacement will be
used on every cell of a skeletal attachment.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped NNReal ENNReal

universe u

namespace EtaleHomotopy.Higher

variable {K : Type u} [MetricSpace K] [CompactSpace K]

private theorem modulus {V : Type*} [MetricSpace V] (f : C(K, V))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ≥0, ∀ x y, dist (f x) (f y) ≤ L.val * dist x y + ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_range f.continuous).isBounded
  let L : ℝ≥0 := ⟨max C 0 / δ, div_nonneg (le_max_right _ _) hδ.le⟩
  refine ⟨L, fun x y ↦ ?_⟩
  rcases lt_or_ge (dist x y) δ with h | h
  · exact (hd h).le.trans (le_add_of_nonneg_left (mul_nonneg L.val_nonneg dist_nonneg))
  · have hl : max C 0 = L.val * δ := (div_mul_cancel₀ _ hδ.ne').symm
    exact (hC (mem_range_self x) (mem_range_self y)).trans
      (((le_max_left C 0).trans_eq hl).trans
        ((mul_le_mul_of_nonneg_left h L.val_nonneg).trans (le_add_of_nonneg_right hε.le)))

private theorem scalar_approx (f : K → ℝ) (hf : Continuous f) (L : ℝ≥0) (ε : ℝ)
    (e : ∀ x y, dist (f x) (f y) ≤ L.val * dist x y + ε) :
    ∃ g : K → ℝ, LipschitzWith L g ∧ ∀ x, dist (f x) (g x) ≤ ε := by
  have hm (x : K) : ∃ z, ∀ y, f z + L.val * dist x z ≤ f y + L.val * dist x y := by
    obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn
      (show (univ : Set K).Nonempty from ⟨x, trivial⟩)
      (f := fun y ↦ f y + L.val * dist x y) (by fun_prop)
    exact ⟨z, fun _ ↦ hz (mem_univ _)⟩
  choose z hz using hm
  let g := fun x ↦ f (z x) + L.val * dist x (z x)
  have hg (x y : K) : g x - g y ≤ L.val * dist x y := by
    have hd := mul_le_mul_of_nonneg_left (dist_triangle x y (z y)) L.val_nonneg
    rw [mul_add] at hd
    unfold g
    linarith only [hd, hz x (z y)]
  refine ⟨g, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [Real.dist_eq, abs_le]
    have ht := hg y x
    rw [dist_comm y x] at ht
    exact ⟨(neg_le_neg ht).trans_eq (neg_sub _ _), hg x y⟩
  · have hle : g x ≤ f x := by
      simpa only [dist_self, mul_zero, add_zero] using hz x x
    have b := e x (z x)
    rw [Real.dist_eq] at b
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    unfold g
    linarith only [le_abs_self (f x - f (z x)), b]

/-- Uniform Lipschitz approximation using the lower envelope of cones in
each coordinate, with a common slope. -/
theorem exists_lipschitz_approx {m : ℕ} (f : C(K, Fin m → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ≥0) (g : K → Fin m → ℝ), LipschitzWith L g ∧ ∀ x, dist (f x) (g x) ≤ ε := by
  obtain ⟨L, hL⟩ := modulus f hε
  choose g hg he using fun i : Fin m ↦ scalar_approx (fun x ↦ f x i) (by fun_prop) L ε
    (fun x y ↦ (dist_le_pi_dist _ _ i).trans (hL x y))
  exact ⟨L, fun x i ↦ g i x, LipschitzWith.of_dist_le_mul fun x y ↦
    (dist_pi_le_iff (mul_nonneg L.val_nonneg dist_nonneg)).mpr fun i ↦
      (hg i).dist_le_mul x y, fun x ↦ (dist_pi_le_iff hε.le).mpr fun i ↦ he i x⟩

/-- A continuous map to a larger dimensional coordinate space admits an
arbitrarily small continuous perturbation missing zero everywhere. -/
theorem exists_avoid_zero {m : ℕ} (hd : dimH (univ : Set K) < m)
    (f : C(K, Fin m → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(K, Fin m → ℝ), ∀ x, g x ≠ 0 ∧ dist (f x) (g x) < ε := by
  have h := half_pos hε
  obtain ⟨L, g, hg, he⟩ := exists_lipschitz_approx f h
  have hs : ¬ ball (0 : Fin m → ℝ) (ε / 2) ⊆ range g := by
    intro hs
    have hc := (dimH_mono hs).trans hg.dimH_range_le
    rw [Real.dimH_ball_pi_fin _ h] at hc
    exact hd.not_ge hc
  obtain ⟨v, hv, hm⟩ := Set.not_subset.mp hs
  refine ⟨⟨fun x ↦ g x - v, hg.continuous.sub continuous_const⟩, fun x ↦ ?_⟩
  refine ⟨fun h ↦ hm ⟨x, sub_eq_zero.mp h⟩, ?_⟩
  have ht : dist (g x) (g x - v) < ε / 2 := by
    rw [dist_eq_norm, sub_sub_cancel]
    exact (dist_zero_right v) ▸ (mem_ball.mp hv)
  exact (dist_triangle _ (g x) _).trans_lt
    ((add_lt_add_of_le_of_lt (he x) ht).trans_eq (add_halves ε))

end EtaleHomotopy.Higher

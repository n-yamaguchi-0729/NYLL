/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Samples
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Weights on grid vertices

The length of the offset interval is the barycentric weight of a
tuple. Partitioning the interval gives normalization, and grouping
the fibers gives naturality. The vertex map is order preserving on
the support even when it is not order preserving on all tuples.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory

namespace EtaleHomotopy.Grid

open Subdivision

variable {n m r : ℕ} [NeZero r]

/-- The sum of the lengths of a finite family of offset intervals. -/
theorem offsets_sum (x : Simplex n) (S : Finset (Tuple r n)) :
    (∑ a ∈ S, volume.real (offsets x a)) = volume.real (⋃ a ∈ S, offsets x a) := by
  symm
  refine measureReal_biUnion_finset ?_ ?_ ?_
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (offset_unique ha hb)
  · intro a _
    rw [offsets_eq]
    exact measurableSet_Ico
  · intro a _
    rw [offsets_eq, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top

/-- The continuous barycentric coordinates in the edgewise grid. -/
def weights (r : ℕ) [NeZero r] (x : Simplex n) : StdSimplex ℝ (Tuple r n) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ volume.real (offsets x a)
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ a : Tuple r n, volume.real (offsets x a) = 1
    have e : (⋃ a ∈ (Finset.univ : Finset (Tuple r n)), offsets x a) = Set.Ico 0 1 := by
      ext s
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h.1, exists_offset r x⟩
    rw [offsets_sum, e, Real.volume_real_Ico_of_le zero_le_one, sub_zero]

theorem weights_apply (x : Simplex n) (a : Tuple r n) :
    (weights r x).weights a = volume.real (offsets x a) := rfl

@[fun_prop]
theorem continuous_weights (r : ℕ) [NeZero r] :
    Continuous (weights (n := n) r) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun a ↦ ?_
  change Continuous (fun x : Simplex n ↦ (weights r x).weights a)
  simp only [weights_apply, offsets_eq, Real.volume_real_Ico]
  exact ((continuous_upper a).sub (continuous_lower a)).max continuous_const

/-- Each tuple with nonzero weight occurs for some offset. -/
theorem offsets_nonempty {x : Simplex n} {a : Tuple r n} (h : (weights r x).weights a ≠ 0) :
    (offsets x a).Nonempty := by
  by_contra! e
  rw [weights_apply, e, measureReal_empty] at h
  exact h rfl

/-- A map of ordered vertex sets sends the chain of sampled tuples to a chain. -/
theorem reindex_mono {f : Fin (n + 1) → Fin (m + 1)} (hf : Monotone f)
    (x : Simplex n) :
    MonotoneOn (reindex f) {a : Tuple r n | (weights r x).weights a ≠ 0} :=
  fun _ ha _ hb hab ↦ Pi.toLex_monotone fun i ↦
    hf (entry_le (offsets_nonempty ha) (offsets_nonempty hb) hab i)

/-- Coordinate formula for pushing a finite probability vector forward. -/
theorem weights_map_sum {A B : Type} [Fintype A] [DecidableEq B]
    (w : StdSimplex ℝ A) (f : A → B) (b : B) :
    (StdSimplex.map f w).weights b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ b = f a), w.weights a := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _
    (fun i ↦ by rw [Finsupp.single_zero]; rfl), Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.single_apply

/-- Grid weights commute with face maps and degeneracy maps. -/
theorem weights_map (r : ℕ) [NeZero r] (x : Simplex n) {f : Fin (n + 1) → Fin (m + 1)}
    (hf : Monotone f) :
    StdSimplex.map (reindex f) (weights r x) = weights r (StdSimplex.map f x) := by
  refine StdSimplex.ext (Finsupp.ext fun b ↦ ?_)
  rw [weights_map_sum]
  simp only [weights_apply, offsets_sum]
  apply congrArg volume.real
  ext s
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨a, rfl, h⟩
    exact offsets_map h hf
  · intro h
    obtain ⟨a, ha⟩ := exists_offset r x h.1
    exact ⟨a, offset_unique h (offsets_map ha hf), ha⟩

end EtaleHomotopy.Grid

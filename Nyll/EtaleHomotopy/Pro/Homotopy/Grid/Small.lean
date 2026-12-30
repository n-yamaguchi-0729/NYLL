/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Deformation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Cover

/-!
# Subdivision into small singular simplices

The edgewise homotopy preserves every small subcomplex during the
whole deformation. At its end, sufficiently fine subdivision sends
an entire singular simplex into the small subcomplex of any open
cover. The grid size can be chosen using only the cover pulled back
to the standard simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial SSet unitInterval

universe u v

namespace EtaleHomotopy.Grid

open Subdivision

variable {n : ℕ} {J : Type v} {Z : TopCat.{u}} (U : J → Set Z)

/-- Points of small simplices in the realization of the singular complex. -/
abbrev smallImage : Set |TopCat.toSSet.obj Z| :=
  Set.range (SSet.toTop.map (smallSimplices U).ι)

theorem point_mem {x : TopCat.toSSet.obj Z _⦋n⦌}
    (hx : x ∈ (smallSimplices U).obj _) (s : Simplex n) : point x s ∈ smallImage U :=
  ⟨point (X := (smallSimplices U).toSSet) ⟨x, hx⟩ s,
    (point_naturality (smallSimplices U).ι ⟨x, hx⟩ s).symm⟩

theorem track_mem (r : ℕ) [NeZero r] {p : |TopCat.toSSet.obj Z|}
    (hp : p ∈ smallImage U) (t : I) : track r Z p t ∈ smallImage U := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨_, x, s, rfl⟩ := exists_point q
  rw [← point_naturality, track_point]
  exact point_mem U (restrict_mem_smallSimplices U x.property (span (vertices r _))) _

/-- An affine simplex on the active grid vertices has mesh at most `n / r`. -/
theorem span_bound (r : ℕ) [NeZero r] (s : Simplex n) :
    VertexBound (span (node ∘ (Subtype.val : Active (weights r s) → Tuple r n)))
      ((n : ℝ) / r) := by
  intro i j k
  rw [span_single, span_single, Function.comp_apply, Function.comp_apply]
  have h (i : Fin (degree (Active (weights r s)) + 1)) :=
    Finsupp.mem_support_iff.mp ((order (Active (weights r s)) i).property)
  simpa only [StdSimplex.map_id] using node_bound (h i) (h j) monotone_id k

/-- The Lebesgue number of a cover of the simplex supplies a uniform grid size. -/
theorem exists_size (V : J → Set (Simplex n)) (hV : ∀ j, IsOpen (V j))
    (hcover : ∀ s, ∃ j, s ∈ V j) :
    ∃ l : ℕ, ∀ r : ℕ, l < r → ∀ m : ℕ, ∀ f : Affine m n,
      VertexBound f ((n : ℝ) / r) → ∃ j, ∀ s, f s ∈ V j := by
  let w : Simplex n → Fin (n + 1) → ℝ := fun t ↦ t.weights
  let e := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  let _ : MetricSpace (Simplex n) :=
    (MetricSpace.induced w e.injective inferInstance).replaceTopology e.eq_induced
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric isCompact_univ hV
    (fun t _ ↦ Set.mem_iUnion.mpr (hcover t))
  obtain ⟨l, hl⟩ := exists_nat_gt ((n : ℝ) / δ)
  refine ⟨l, fun r hr m f hf ↦ ?_⟩
  have he : (n : ℝ) / r < δ := by
    rw [div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hr), mul_comm, ← div_lt_iff₀ hδ]
    exact hl.trans (Nat.cast_lt.mpr hr)
  obtain ⟨j, hj⟩ := hδ' (f (.single 0)) (Set.mem_univ _)
  refine ⟨j, fun s ↦ hj (show f s ∈ Metric.ball (f (.single 0)) δ from ?_)⟩
  change dist (w (f s)) (w (f (.single 0))) < δ
  refine (dist_pi_lt_iff hδ).mpr fun k ↦ ?_
  rw [Real.dist_eq]
  exact (hf.apply _ _ _).trans_lt he

/-- A whole singular simplex maps into the small realization after subdivision. -/
theorem track_one_mem (x : TopCat.toSSet.obj Z _⦋n⦌) (r : ℕ) [NeZero r]
    (h : ∀ m, ∀ f : Affine m n, VertexBound f ((n : ℝ) / r) →
      ∃ j, ∀ s, TopCat.toSSetObjEquiv Z _ x (f s) ∈ U j) (s : Simplex n) :
    track r Z (point x s) 1 ∈ smallImage U := by
  rw [track_point, interpolate_one, ← evaluate_active]
  apply point_mem
  exact (mem_smallSimplices U _).mpr (h _ _ (span_bound r s))

end EtaleHomotopy.Grid

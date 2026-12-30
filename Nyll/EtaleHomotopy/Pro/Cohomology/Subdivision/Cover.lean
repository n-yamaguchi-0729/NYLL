/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Mesh
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Small singular simplices

A singular simplex is small for a cover if its entire image is contained
in one member. A Lebesgue number on the standard simplex gives a uniform
subdivision depth for all the pieces of any given singular simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Subdivision

variable {X : TopCat.{u}} {I : Type v} (U : I → Set X) {m n : ℕ}

/-- The inclusion of a subspace, viewed as a morphism of spaces. -/
def inclusion (V : Set X) : TopCat.of V ⟶ X := TopCat.ofHom ⟨_, continuous_subtypeVal⟩

/-- The union of the singular simplicial sets of the members of the cover. -/
def smallSimplices : (TopCat.toSSet.obj X).Subcomplex :=
  ⨆ i, SSet.Subcomplex.range (TopCat.toSSet.map (inclusion (U i)))

/-- Smallness can be tested on the image of the underlying continuous map. -/
theorem mem_smallSimplices (x : TopCat.toSSet.obj X _⦋n⦌) :
    x ∈ (smallSimplices U).obj _ ↔ ∃ i, ∀ t, TopCat.toSSetObjEquiv X _ x t ∈ U i := by
  rw [smallSimplices, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine exists_congr fun i ↦ ?_
  constructor
  · rintro ⟨y, rfl⟩ t
    exact (TopCat.toSSetObjEquiv (TopCat.of (U i)) _ y t).property
  · intro h
    let g : C(Simplex n, U i) := ⟨fun t ↦ ⟨TopCat.toSSetObjEquiv X _ x t, h t⟩,
      (TopCat.toSSetObjEquiv X _ x).continuous.subtype_mk h⟩
    exact ⟨(TopCat.toSSetObjEquiv (TopCat.of (U i)) _).symm g, rfl⟩

/-- Affine restrictions preserve smallness. -/
theorem restrict_mem_smallSimplices {x : TopCat.toSSet.obj X _⦋n⦌}
    (h : x ∈ (smallSimplices U).obj _) (f : Affine m n) :
    restrict x f ∈ (smallSimplices U).obj _ := by
  obtain ⟨i, hi⟩ := (mem_smallSimplices U x).mp h
  exact (mem_smallSimplices U _).mpr ⟨i, fun t ↦ hi (f t)⟩

/-- For every singular simplex there is a subdivision depth at which
all restrictions with the corresponding mesh bound are small. -/
theorem exists_subdivision_depth (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (x : TopCat.toSSet.obj X _⦋n⦌) :
    ∃ l : ℕ, ∀ f : Affine n n, VertexBound f (ratio n ^ l) →
      restrict x f ∈ (smallSimplices U).obj _ := by
  let σ : C(Simplex n, X) := TopCat.toSSetObjEquiv X _ x
  let w : Simplex n → Fin (n + 1) → ℝ := fun t ↦ t.weights
  let e := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  let _ : MetricSpace (Simplex n) :=
    (MetricSpace.induced w e.injective inferInstance).replaceTopology e.eq_induced
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric
    (c := fun i ↦ σ ⁻¹' U i) isCompact_univ (fun i ↦ (hU i).preimage σ.continuous)
    (fun t _ ↦ Set.mem_iUnion.mpr (hcover (σ t)))
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hδ (ratio_lt_one n)
  refine ⟨l, fun f hf ↦ (mem_smallSimplices U _).mpr ?_⟩
  obtain ⟨i, hi⟩ := hδ' (f (.single 0)) (Set.mem_univ _)
  refine ⟨i, fun t ↦ hi (show f t ∈ Metric.ball (f (.single 0)) δ from ?_)⟩
  change dist (w (f t)) (w (f (.single 0))) < δ
  refine (dist_pi_lt_iff hδ).mpr fun k ↦ ?_
  rw [Real.dist_eq]
  exact (hf.apply _ _ _).trans_lt hl

end EtaleHomotopy.Subdivision

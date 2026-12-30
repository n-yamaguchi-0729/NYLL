/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy invariance of compact-open mapping spaces

While composition of two arbitrary variable continuous maps requires
care with the compact-open topology, precomposition along a homotopy
is jointly continuous. A small compact interval around the given time
and a compact subset of the source have compact image under the homotopy.
-/

@[expose] public section

noncomputable section

open ContinuousMap Set Filter Topology
open scoped unitInterval

namespace EtaleHomotopy.CW

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (Z : Type*) [TopologicalSpace Z] {f g : C(X, Y)}

/-- Precomposition along a homotopy is jointly continuous in time and
the map being precomposed. -/
theorem continuous_precomp_homotopy (H : f.Homotopy g) :
    Continuous fun p : I × C(Y, Z) ↦ p.2.comp (H.curry p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, h⟩
  apply tendsto_nhds_compactOpen.mpr
  intro K hK U hU hKU
  have hall : ({t} : Set I) ×ˢ K ⊆ (h ∘ H) ⁻¹' U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    obtain rfl : s = t := hs
    exact hKU hx
  obtain ⟨V, W, hV, _, ht, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton hK
    (hU.preimage (h.continuous.comp H.continuous)) hall
  obtain ⟨L, hL, htL, hLV⟩ := exists_compact_subset hV (ht (mem_singleton t))
  have hmap : MapsTo h (H '' (L ×ˢ K)) U := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact hVW (mk_mem_prod (hLV hs) (hW hx))
  refine eventually_of_mem (prod_mem_nhds (mem_interior_iff_mem_nhds.mp htL)
    (eventually_mapsTo ((hL.prod hK).image H.continuous) hU hmap)) ?_
  rintro ⟨s, k⟩ ⟨hs, hk⟩ x hx
  exact hk (mem_image_of_mem H (mk_mem_prod hs hx))

/-- The homotopy between precomposition maps. -/
def precompHomotopy (H : f.Homotopy g) :
    (compRightContinuousMap Z f).Homotopy (compRightContinuousMap Z g) where
  toFun p := p.2.comp (H.curry p.1)
  continuous_toFun := continuous_precomp_homotopy Z H
  map_zero_left h := ContinuousMap.ext fun x ↦ congrArg h (H.map_zero_left x)
  map_one_left h := ContinuousMap.ext fun x ↦ congrArg h (H.map_one_left x)

/-- Precomposition by a homotopy equivalence is a homotopy equivalence. -/
def precompEquiv (e : X ≃ₕ Y) : C(Y, Z) ≃ₕ C(X, Z) where
  toFun := compRightContinuousMap Z e.toFun
  invFun := compRightContinuousMap Z e.invFun
  left_inv := ⟨precompHomotopy Z e.right_inv.some⟩
  right_inv := ⟨precompHomotopy Z e.left_inv.some⟩

end EtaleHomotopy.CW

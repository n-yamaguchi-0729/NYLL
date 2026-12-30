/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Sequential colimits of closed embeddings

Each space of a sequence of closed embeddings sits as a closed
subspace of its colimit. The argument computes inverse images of
closed subsets along all structure maps.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Cell.Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
  (hs : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))))

/-- Evaluation of the cocone relation at a point. -/
theorem ι_map (c : Cocone F) {i j : ℕ} (h : i ≤ j) (x : F.obj i) :
    c.ι.app j (F.map (homOfLE h) x) = c.ι.app i x :=
  ConcreteCategory.congr_hom (c.w (homOfLE h)) x

/-- The ranges of the cocone legs form an increasing sequence. -/
theorem range_mono (c : Cocone F) {i j : ℕ} (h : i ≤ j) :
    Set.range (c.ι.app i) ⊆ Set.range (c.ι.app j) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ι_map c h x⟩

include hs

/-- Closed embeddings on consecutive stages give closed embeddings on all transitions. -/
theorem map_closed {i j : ℕ} (h : i ≤ j) : IsClosedEmbedding (F.map (homOfLE h)) := by
  induction h with
  | refl =>
    change IsClosedEmbedding (F.map (𝟙 i))
    rw [F.map_id]
    exact IsClosedEmbedding.id
  | @step j h ih =>
    rw [← homOfLE_comp h (Nat.le_succ j), F.map_comp]
    exact (hs j).comp ih

include hc

/-- Each stage maps injectively into the colimit. -/
theorem ι_injective (n : ℕ) : Function.Injective (c.ι.app n) := by
  intro x y e
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget TopCat) hc) (i := n) x y).mp e
  exact (map_closed hs f.le).injective hf

/-- Each stage embeds as a closed subspace of the colimit. -/
theorem ι_closed (i : ℕ) : IsClosedEmbedding (c.ι.app i) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (c.ι.app i).hom.continuous
    (ι_injective hc hs i) fun S hS ↦ ?_
  apply (TopCat.isClosed_iff_of_isColimit _ hc _).mpr
  intro j
  obtain h | h := le_total i j
  · have e : (c.ι.app j) ⁻¹' ((c.ι.app i) '' S) = (F.map (homOfLE h)) '' S := by
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        exact ⟨x, hx, ι_injective hc hs j ((ι_map c h x).trans e)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (ι_map c h x).symm⟩
    rw [e]
    exact (map_closed hs h).isClosedMap _ hS
  · have e : (c.ι.app j) ⁻¹' ((c.ι.app i) '' S) = (F.map (homOfLE h)) ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        change F.map (homOfLE h) y ∈ S
        exact (ι_injective hc hs i (e.trans (ι_map c h y).symm)) ▸ hx
      · exact fun hy ↦ ⟨_, hy, ι_map c h y⟩
    rw [e]
    exact hS.preimage (F.map (homOfLE h)).hom.continuous

end EtaleHomotopy.Cell.Sequential

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Simplex

/-!
# Pasting maps on the faces of a simplex

The finite disjoint union of realized facets maps onto the realized
boundary by a quotient map. Distinct facets intersect only in their
own boundaries.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Topology
open scoped Simplicial

universe u

namespace EtaleHomotopy.Singular

open Cell

variable {n : ℕ} {i j : Fin (n + 2)} {x y : ambient.{u} n}

theorem facet_injective (i : Fin (n + 2)) : Function.Injective (facet.{u} i) := by
  intro x y e
  have h := congrArg (coords _ ∘ inclusion _) e
  simp only [Function.comp_apply, coords_facet] at h
  exact (coords n).injective (StdSimplex.ext
    (Finsupp.mapDomain_injective Fin.succAbove_right_injective (congrArg StdSimplex.weights h)))

/-- An overlap with another face lies on the boundary of this face. -/
theorem mem_boundary_of_overlap (e : facet i x = facet j y) (hij : i ≠ j) :
    x ∈ Set.range (inclusion n) := by
  have h : (coords _ (inclusion _ (facet i x))).weights j = 0 := by
    rw [e, coords_facet]
    exact (mem_face_iff j _).mp ⟨_, rfl⟩
  have hj : j ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact hij.symm
  obtain ⟨k, rfl⟩ := hj
  rw [coords_facet, StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective] at h
  rw [range_inclusion]
  exact ⟨k, h⟩

private def cover (z : Fin (n + 2) × ambient.{u} n) : shell.{u} (n + 1) :=
  facet z.1 z.2

private theorem cover_quotient (n : ℕ) : IsQuotientMap (cover.{u} (n := n)) := by
  have hc : Continuous (cover.{u} (n := n)) :=
    continuous_prod_of_discrete_left.mpr fun i ↦ (facet i).hom.continuous
  have h₂ : T2Space (ambient.{u} (n + 1)) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ _).comp (coords _).isEmbedding).t2Space
  have : T2Space (shell.{u} (n + 1)) := (inclusion_closed _).isEmbedding.t2Space
  have : CompactSpace (ambient.{u} n) := (coords n).symm.compactSpace
  refine hc.isClosedMap.isQuotientMap hc fun a ↦ ?_
  obtain ⟨i, x, rfl⟩ := exists_facet a
  exact ⟨(i, x), rfl⟩

/-- Paste a continuous family of maps given on all facets. -/
theorem paste_facets {T : Type*} [TopologicalSpace T] (G : Fin (n + 2) → C(ambient.{u} n, T))
    (h : ∀ i j a b, facet i a = facet j b → G i a = G j b) :
    ∃ g : C(shell.{u} (n + 1), T), ∀ i a, g (facet i a) = G i a := by
  let q := cover_quotient.{u} n
  choose p hp using q.surjective
  let g (a : shell.{u} (n + 1)) := G (p a).1 (p a).2
  have he (z : Fin (n + 2) × ambient.{u} n) : g (cover z) = G z.1 z.2 :=
    h _ _ _ _ (hp (cover z))
  refine ⟨⟨g, q.continuous_iff.mpr ?_⟩, fun i a ↦ he (i, a)⟩
  rw [show g ∘ cover = fun z ↦ G z.1 z.2 from funext he]
  exact continuous_prod_of_discrete_left.mpr fun i ↦ (G i).continuous

end EtaleHomotopy.Singular

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Boundary

/-!
# The realized boundary is a closed embedding

Two face representatives with the same coordinates differ by a change
of face through their intersection. We factor the simplicial operator
of the intersection through the other face to prove that the two
representatives are already equal in the realization of the boundary.
-/

@[expose] public section

open CategoryTheory Limits Opposite Convexity SSet Topology
open scoped Simplicial

universe u

namespace EtaleHomotopy.Cell

variable {n : ℕ}

private theorem facet_injective (i : Fin (n + 2)) {x y : ambient.{u} n}
    (h : inclusion (n + 1) (facet i x) = inclusion (n + 1) (facet i y)) :
    x = y := by
  have e := congrArg (coords (n + 1)) h
  rw [coords_facet, coords_facet] at e
  apply (coords n).injective
  exact StdSimplex.ext (Finsupp.mapDomain_injective Fin.succAbove_right_injective
    (congrArg StdSimplex.weights e))

private theorem change_facet {i j : Fin (n + 3)} (k : Fin (n + 2))
    (hk : i.succAbove k = j) (z : ambient.{u} n) :
    ∃ y : ambient (n + 1),
      facet j y = facet i (SSet.toTop.map (stdSimplex.δ k) z) := by
  subst j
  let f := SimplexCategory.δ k ≫ SimplexCategory.δ i
  have hf : ∀ a, f.toOrderHom a ≠ i.succAbove k := by
    intro a h
    change i.succAbove (k.succAbove a) = i.succAbove k at h
    exact k.succAbove_ne a (Fin.succAbove_right_injective h)
  let g := SimplexCategory.factor_δ f (i.succAbove k)
  have e : stdSimplex.{u}.map g ≫ SSet.boundary.ι (i.succAbove k) =
      stdSimplex.δ k ≫ SSet.boundary.ι i := by
    apply (cancel_mono (∂Δ[n + 2]).ι).mp
    rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    change stdSimplex.map g ≫ stdSimplex.map (SimplexCategory.δ _) =
      stdSimplex.map (SimplexCategory.δ k) ≫ stdSimplex.map (SimplexCategory.δ i)
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp, SimplexCategory.factor_δ_spec f _ hf]
  have e' := SSet.toTop.congr_map e
  rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at e'
  exact ⟨SSet.toTop.map (stdSimplex.map g) z, ConcreteCategory.congr_hom e' z⟩

private theorem exists_facet_of_zero (i j : Fin (n + 2)) (x : ambient.{u} n)
    (h : (coords (n + 1) (inclusion (n + 1) (facet i x))).weights j = 0) :
    ∃ y : ambient n, facet j y = facet i x := by
  obtain rfl | hji := eq_or_ne j i
  · exact ⟨x, rfl⟩
  have hr : j ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact hji
  obtain ⟨k, rfl⟩ := hr
  rw [coords_facet, StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective] at h
  obtain ⟨z, hz⟩ := (mem_face_iff k _).mpr h
  cases n with
  | zero =>
    obtain ⟨a⟩ := z.nonempty
    exact Fin.elim0 a
  | succ n =>
    have e : SSet.toTop.map (stdSimplex.δ k) ((coords n).symm z) = x := by
      apply (coords (n + 1)).injective
      erw [coords_map (SimplexCategory.δ k), Homeomorph.apply_symm_apply]
      exact hz
    rw [← e]
    exact change_facet k rfl _

/-- A point of the realized boundary is determined by its image in the simplex. -/
theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion.{u} n) := by
  intro x y e
  cases n with
  | zero => exact (empty_shell_zero.false x).elim
  | succ n =>
    obtain ⟨i, p, rfl⟩ := exists_facet x
    obtain ⟨j, q, rfl⟩ := exists_facet y
    have h : (coords (n + 1) (inclusion (n + 1) (facet i p))).weights j = 0 := by
      rw [e, coords_facet]
      exact (mem_face_iff j _).mp ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ := exists_facet_of_zero i j p h
    rw [← hq'] at e ⊢
    exact congrArg (facet j) (facet_injective j e)

/-- The realized boundary inclusion is a closed embedding in every dimension. -/
theorem inclusion_closed (n : ℕ) : IsClosedEmbedding (inclusion.{u} n) := by
  have : CompactSpace (shell.{u} n) := compact_shell n
  have : T2Space (ambient.{u} n) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ _).comp (coords n).isEmbedding).t2Space
  exact (inclusion n).hom.continuous.isClosedEmbedding (inclusion_injective n)

end EtaleHomotopy.Cell

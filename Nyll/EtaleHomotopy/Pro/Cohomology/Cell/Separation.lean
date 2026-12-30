/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Skeleton

/-!
# Separation for the realized skeletal filtration

A pushout attaching a space along a closed embedding preserves the
T₁ property of the two pieces. This suffices for compactness arguments
on the colimit of the realized stages.
-/

@[expose] public section

open CategoryTheory Limits Convexity Topology SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Excision

/-- Gluing two T₁ spaces along a closed embedding gives a T₁ space. -/
theorem Excision.Space.t1Space {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D}
    {r : B ⟶ P} {b : D ⟶ P} (sq : IsPushout t l r b) (ht : IsClosedEmbedding t)
    [T1Space B] [T1Space D] : T1Space P := by
  refine ⟨fun p ↦ ?_⟩
  by_cases hp : p ∈ Set.range b
  · obtain ⟨y, rfl⟩ := hp
    rw [← Set.image_singleton]
    exact (Space.isClosedEmbedding sq ht).isClosedMap _ isClosed_singleton
  obtain ⟨x, rfl⟩ := (Space.cases_point sq p).resolve_right hp
  rw [Space.isClosed_iff sq]
  constructor
  · have hr : r ⁻¹' ({r x} : Set P) = {x} := by
      ext y
      change r y = r x ↔ y = x
      exact ⟨fun e ↦ Space.injOn_preimage sq ht (show r y ∉ Set.range b from e.symm ▸ hp)
        hp e, congrArg _⟩
    rw [hr]
    exact isClosed_singleton
  · have hb : b ⁻¹' ({r x} : Set P) = ∅ :=
      Set.eq_empty_of_forall_notMem fun y e ↦ hp ⟨y, e⟩
    rw [hb]
    exact isClosed_empty

namespace Cell

variable (X : SSet.{u})

/-- Every inclusion between consecutive realized stages is a closed embedding. -/
theorem step_closed (n : ℕ) : IsClosedEmbedding (SSet.toTop.map (step X n)) :=
  Space.isClosedEmbedding
    ((relativeCellComplexOfMono.isPushout (emptyIn X) n).flip.map SSet.toTop)
    (attachingDeformation X n).closed

private theorem copies_t1 (I : Type u) (n : ℕ) : T1Space |sum I (Δ[n] : SSet.{u})| := by
  have : T2Space (ambient.{u} n) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ _).comp (coords n).isEmbedding).t2Space
  have : T1Space (copies I (ambient n)) :=
    inferInstanceAs (T1Space ((TopCat.discrete.obj I) × ambient.{u} n))
  exact (TopCat.homeoOfIso (realizedIso I (Δ[n] : SSet.{u}))).symm.t1Space

/-- Each realized stage is T₁. -/
theorem stage_t1 (n : ℕ) : T1Space |stage X n| := by
  induction n with
  | zero => exact ⟨fun p ↦ ((empty_realization_zero X).false p).elim⟩
  | succ n ih =>
    have : T1Space |(skeletonOfMono (emptyIn X) n).toSSet| := ih
    have := copies_t1 (relativeCellComplexOfMono.Cell (emptyIn X) n) n
    exact Space.t1Space
      ((relativeCellComplexOfMono.isPushout (emptyIn X) n).flip.map SSet.toTop)
      (attachingDeformation X n).closed

end Cell

end EtaleHomotopy

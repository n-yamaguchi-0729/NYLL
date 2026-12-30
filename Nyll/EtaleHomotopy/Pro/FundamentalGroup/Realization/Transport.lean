/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Simplex
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Sequential
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Separation
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.SingularColimit

/-!
# Edge transport agrees with transport on the singular realization

Attach all nondegenerate simplices in a given dimension at once. Their
boundaries have smaller dimension, allowing induction. The realization
of the skeletal filtration has closed inclusions and T₁ stages, so its
singular simplicial set is the colimit of the singular simplicial sets
of the stages. This yields the comparison without dimension bounds.
-/

@[expose] public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Cell EdgeCocycle

namespace TransportComparison

variable {G : Type u} [Group G]

/-- Transport comparison for disjoint copies. -/
theorem copies {A : SSet.{u}} (hA : TransportComparison G A) (I : Type u) :
    TransportComparison G (Cell.sum I A) :=
  Comparison.of_discrete (coproductIsCoproduct (fun _ : I ↦ A))
    (realizedSingularIsColimit I A)
    (Functor.whiskerLeft (Discrete.functor (fun _ : I ↦ A)) sSetTopAdj.unit)
    (sSetTopAdj.unit.app _) (fun _ ↦ sSetTopAdj.unit.naturality _) (fun _ ↦ hA)

/-- The unit is already an isomorphism at the empty stage. -/
theorem stage_zero (G : Type u) [Group G] (X : SSet.{u}) :
    TransportComparison G (stage X 0) := by
  have : IsIso (sSetTopAdj.unit.app (stage X 0)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun x ↦ (empty_stage_zero X m).false x |>.elim, ?_⟩
    intro y
    exact (empty_realization_zero X).false
      (TopCat.toSSetObjEquiv _ _ y (Convexity.StdSimplex.single 0)) |>.elim
  exact Comparison.of_iso G (asIso (sSetTopAdj.unit.app (stage X 0)))

/-- Comparison on each skeleton, by simultaneous attachment of cells. -/
theorem stage_comparison (G : Type u) [Group G] (n : ℕ) (X : SSet.{u}) :
    TransportComparison G (stage X n) := by
  induction n generalizing X with
  | zero => exact stage_zero G X
  | succ n ih =>
    have hb : TransportComparison G (∂Δ[n] : SSet.{u}) :=
      of_iso (stageIso _ n) (ih _)
    exact of_attachment (relativeCellComplexOfMono.isPushout (emptyIn X) n).flip
      (attachingDeformation X n) (hb.copies _) ((simplex G n).copies _) (ih X)

end TransportComparison

/-- The realization unit is a comparison for transport with arbitrary group coefficients. -/
theorem transportComparison (G : Type u) [Group G] (X : SSet.{u}) :
    TransportComparison G X := by
  have : ∀ n, T1Space (((filtration X) ⋙ SSet.toTop).obj n) := stage_t1 X
  have h := (relativeCellComplex X).isColimit
  refine Comparison.of_sequential h
    (Sequential.singularIsColimit (isColimitOfPreserves SSet.toTop h) (step_closed X))
    (Functor.whiskerLeft (filtration X) sSetTopAdj.unit) (sSetTopAdj.unit.app X)
    (fun n ↦ sSetTopAdj.unit.naturality _) (fun n ↦ TransportComparison.stage_comparison G n X) ?_
  intro n
  have : Mono (SSet.toTop.map (step X n)) :=
    (TopCat.mono_iff_injective _).mpr (step_closed X n).injective
  exact inferInstanceAs (Mono (TopCat.toSSet.map (SSet.toTop.map (step X n))))

end EtaleHomotopy

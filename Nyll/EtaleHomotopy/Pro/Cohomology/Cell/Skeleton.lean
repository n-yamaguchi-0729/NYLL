/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.CopiesNeighborhood
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.CopiesColimit
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Realization comparison on finite skeleta

In degree `n` the next stage of the skeletal filtration is obtained by
attaching a coproduct of `n`-simplices along their boundaries. Since each
boundary is already its own preceding skeleton, induction simultaneously
proves the integral comparison on all skeleta and on every simplicial set
of bounded dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet Topology
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Excision

namespace Cell

variable (X : SSet.{u})

/-- The inclusion of the empty simplicial subset. -/
abbrev emptyIn := (Subcomplex.ι ⊥ : _ ⟶ X)

/-- The skeletal filtration, starting with the empty simplicial set. -/
abbrev filtration : ℕ ⥤ SSet.{u} := (relativeCellComplex X).F

/-- The stage consisting of the simplices generated in dimensions less than `n`. -/
abbrev stage (n : ℕ) := (filtration X).obj n

/-- Inclusion of the `n`th stage into the next stage. -/
abbrev step (n : ℕ) : stage X n ⟶ stage X (n + 1) :=
  relativeCellComplexOfMono.r (emptyIn X) n

/-- A dimension bound identifies the corresponding stage with the whole simplicial set. -/
def stageIso (n : ℕ) [X.HasDimensionLT n] : stage X n ≅ X := by
  have e : skeletonOfMono (emptyIn X) n = ⊤ := by
    rw [← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
    intro d x _
    apply skeleton_le_skeletonOfMono (emptyIn X) n _
    rw [mem_skeleton_obj_iff_of_nonDegenerate]
    by_contra! hd
    exact (X.nonDegenerate_eq_empty_of_hasDimensionLT n d hd).le x.property
  exact Subcomplex.eqToIso e ≪≫ Subcomplex.topIso X

/-- The zeroth stage has no simplices. -/
theorem empty_stage_zero (m : SimplexCategoryᵒᵖ) : IsEmpty ((stage X 0).obj m) :=
  ⟨fun x ↦ ((relativeCellComplex X).isoBot.hom.app m x).property⟩

/-- The realization of the zeroth stage has no points. -/
theorem empty_realization_zero : IsEmpty |stage X 0| := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨m, σ, _, _⟩ := exists_simplex_realization _ p
  exact (empty_stage_zero X _).false (SSet.yonedaEquiv σ)

/-- The attaching map at every stage has a neighborhood deformation retraction. -/
def attachingDeformation (n : ℕ) :
    NeighborhoodDeformation (SSet.toTop.map (relativeCellComplexOfMono.l (emptyIn X) n)) :=
  copiesNeighborhood (relativeCellComplexOfMono.Cell (emptyIn X) n) (∂Δ[n]).ι
    (neighborhoodDeformation n)

end Cell

namespace IntegralComparison

open Cell

/-- The integral realization comparison is invariant under simplicial isomorphism. -/
theorem of_iso {X Y : SSet.{u}} (e : X ≅ Y) (h : IntegralComparison X) :
    IntegralComparison Y := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  unfold IntegralComparison at h ⊢
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (integralChains.mapIso e)
    (integralChains.mapIso (T.mapIso e)) ?_)).mp h
  exact (integralChains.map_comp _ _).symm.trans ((integralChains.congr_map
    (sSetTopAdj.unit.naturality e.hom)).trans (integralChains.map_comp _ _))

/-- The comparison for the empty stage is induced by a simplicial isomorphism. -/
theorem stage_zero (X : SSet.{u}) : IntegralComparison (stage X 0) := by
  have : IsIso (sSetTopAdj.unit.app (stage X 0)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun x ↦ (empty_stage_zero X m).false x |>.elim, ?_⟩
    intro y
    exact (empty_realization_zero X).false
      (TopCat.toSSetObjEquiv _ _ y (Convexity.StdSimplex.single 0)) |>.elim
  unfold IntegralComparison
  infer_instance

/-- The comparison holds on every finite stage, without a finiteness
assumption on the number of cells in a given dimension. -/
theorem stage_comparison (n : ℕ) (X : SSet.{u}) : IntegralComparison (stage X n) := by
  induction n generalizing X with
  | zero => exact stage_zero X
  | succ n ih =>
    have hb : IntegralComparison (∂Δ[n] : SSet.{u}) :=
      of_iso (stageIso _ n) (ih _)
    have hs : IntegralComparison (Δ[n] : SSet.{u}) :=
      quasiIso_realizationUnit_stdSimplex Subdivision.integral.{u} n
    have := (relativeCellComplexOfMono.isPullback (emptyIn X) n).mono_snd_of_mono
    exact of_attachment (relativeCellComplexOfMono.isPushout (emptyIn X) n).flip
      (attachingDeformation X n) (hb.copies _) (hs.copies _) (ih X)

/-- Integral realization comparison for simplicial sets of bounded dimension. -/
theorem of_dimension (X : SSet.{u}) (n : ℕ) [X.HasDimensionLT n] :
    IntegralComparison X :=
  of_iso (stageIso X n) (stage_comparison n X)

end IntegralComparison

end EtaleHomotopy

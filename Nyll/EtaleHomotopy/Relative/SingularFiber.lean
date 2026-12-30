/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathPullback
public import Nyll.EtaleHomotopy.Relative.PathResolution
public import Nyll.EtaleHomotopy.Relative.SingularKan

/-!
# Fibration model of the relative homotopy fiber

The pair used in the comparison diagram computes a pullback after
factoring the distinguished vertex of the singular target as a weak
equivalence followed by a Kan fibration. The map to the original
source is represented by the projection of this pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EtaleHomotopy

namespace PointedPair

open Coskeleton SimplicialPath

variable (A : PointedPair.{u})

/-- The singular target used by the path model is Kan in all dimensions. -/
instance singularTarget_kan : SSet.KanComplex A.singularTarget.right.right :=
  GeometricHorn.singularKanComplex (SSet.toTop.obj A.right.right)

/-- The concrete simplicial set representing the homotopy fiber. -/
abbrev resolvedFiber : PointedSSet.{u} := A.singularTarget.pathPair.naiveFiber

/-- Forget the path and recover the original point. -/
def resolvedProjection : A.resolvedFiber ⟶ A.left :=
  A.singularTarget.pathPair.fiberInclusion ≫ A.singularTarget.pathProjection

/-- The path recorded by a point of the resolved fiber. -/
def resolvedPath : A.resolvedFiber ⟶ basedPaths A.singularTarget.right :=
  Under.homMk A.singularTarget.pathFiberSnd (by
    apply based_ext A.singularTarget.right
    have h : A.resolvedFiber.hom ≫ A.singularTarget.pathFiberInclusion =
        A.singularTarget.mappingPath.hom := A.singularTarget.pathPair.naiveFiber_point
    rw [Category.assoc, pathFiberSnd_inclusion, ← Category.assoc, h, basedPaths_point,
      mappingPath_snd])

/-- The resolved fiber is the pullback of a Kan fibration, obtained by
factoring the marked vertex through a weak equivalence. -/
theorem resolvedFiber_pullback :
    let Y := A.singularTarget.right
    let p := (basedStart Y).right
    (basedPaths Y).hom ≫ p = Y.hom ∧
      simplicialWeakEquivalences (basedPaths Y).hom ∧ Fibration p ∧
      IsPullback A.resolvedPath.right A.resolvedProjection.right p
        (A.hom.right ≫ (singularUnit.app A.right).right) := by
  obtain ⟨h, hw, hp⟩ := basedPaths_factorization A.singularTarget.right
  exact ⟨h, hw, hp, A.singularTarget.isPullback_pathFiber⟩

/-- The projection from this model of the homotopy fiber is itself a Kan fibration. -/
instance resolvedProjection_fibration : Fibration A.resolvedProjection.right :=
  A.singularTarget.pathFiberFst_fibration

/-- The map of the resolved pair is a fibration when the given source is Kan. -/
theorem resolvedMap_fibration [h : SSet.KanComplex A.left.right] :
    Fibration (pathResolution.obj A).hom.right := by
  have : SSet.KanComplex A.singularTarget.left.right := h
  exact A.singularTarget.pathEvaluation_fibration

/-- The constant-path comparison has the ordinary projection as composite. -/
theorem resolvedProjection_comp :
    fiberMap (toPathResolution.app A) ≫ A.resolvedProjection = A.fiberInclusion := by
  change fiberMap (toPathResolution.app A) ≫ (pathResolution.obj A).fiberInclusion ≫
    A.singularTarget.pathProjection = _
  erw [fiberMap_inclusion_assoc, toPathResolution_left]
  exact (congrArg (A.fiberInclusion ≫ ·) A.singularTarget.pathSection_projection).trans
    (Category.comp_id _)

end PointedPair

namespace PairHomotopyCategory

/-- The inverse of the canonical source comparison forgets the path. -/
theorem sourcePathIso_inv_app (A : PairHomotopyCategory.{u}) :
    sourcePathIso.inv.app A = pointedHomotopyType.map A.as.singularTarget.pathProjection := by
  apply (cancel_epi (sourcePathIso.hom.app A)).mp
  rw [sourcePathIso.hom_inv_id_app]
  change 𝟙 _ = pointedHomotopyType.map (PointedPair.toPathResolution.app A.as).left ≫ _
  rw [PointedPair.toPathResolution_left]
  exact ((pointedHomotopyType.map_comp A.as.singularTarget.pathSection
    A.as.singularTarget.pathProjection).symm.trans
      ((congrArg pointedHomotopyType.map A.as.singularTarget.pathSection_projection).trans
        (pointedHomotopyType.map_id _))).symm

/-- Stage formula for the natural comparison to the original source. -/
theorem homotopyToSource_app (A : PairHomotopyCategory.{u}) :
    homotopyToSource.app A = pointedHomotopyType.map A.as.resolvedProjection := by
  rw [homotopyToSource, NatTrans.comp_app, sourcePathIso_inv_app]
  exact (pointedHomotopyType.map_comp A.as.singularTarget.pathPair.fiberInclusion
    A.as.singularTarget.pathProjection).symm

end PairHomotopyCategory

end EtaleHomotopy

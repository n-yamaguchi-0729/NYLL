/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathFibration
public import Nyll.EtaleHomotopy.Relative.NaiveFiber

/-!
# The based path fibration

Paths ending at the distinguished vertex form a pointed simplicial
set. Evaluation at zero is obtained by base change from simultaneous
evaluation at the two endpoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EtaleHomotopy.SimplicialPath

variable (Y : PointedSSet.{u})

/-- The arrow evaluating a path at its final endpoint. -/
def finishPair : PointedPair.{u} := Arrow.mk (atOne Y)

/-- Paths with prescribed final endpoint at the marked vertex. -/
abbrev basedPaths : PointedSSet.{u} := (finishPair Y).naiveFiber

/-- Include paths ending at the basepoint into all paths. -/
def basedInclusion : (basedPaths Y).right ⟶ paths Y.right :=
  (finishPair Y).fiberFst

/-- The unique map to the base vertex. -/
def basedVertex : (basedPaths Y).right ⟶ Δ[0] :=
  (finishPair Y).fiberSnd

/-- Initial point of the path ending at the basepoint. -/
def basedStart : basedPaths Y ⟶ Y :=
  (finishPair Y).fiberInclusion ≫ atZero Y

@[reassoc]
theorem basedInclusion_start : basedInclusion Y ≫ start Y.right = (basedStart Y).right := rfl

@[reassoc]
theorem basedInclusion_finish :
    basedInclusion Y ≫ finish Y.right = basedVertex Y ≫ Y.hom :=
  (finishPair Y).fiber_condition

@[reassoc]
theorem basedPaths_point :
    (basedPaths Y).hom ≫ basedInclusion Y = Y.hom ≫ constant Y.right :=
  (finishPair Y).naiveFiber_point

/-- The universal lift of a path ending at the basepoint. -/
def basedLift {Z : SSet.{u}} (p : Z ⟶ paths Y.right) (s : Z ⟶ Δ[0])
    (h : p ≫ finish Y.right = s ≫ Y.hom) : Z ⟶ (basedPaths Y).right :=
  (finishPair Y).liftToFiber p s h

@[reassoc]
theorem basedLift_inclusion {Z : SSet.{u}} (p : Z ⟶ paths Y.right) (s : Z ⟶ Δ[0])
    (h : p ≫ finish Y.right = s ≫ Y.hom) :
    basedLift Y p s h ≫ basedInclusion Y = p :=
  (finishPair Y).liftToFiber_fst _ _ _

/-- A based path is determined by the underlying path. -/
theorem based_ext {Z : SSet.{u}} {a b : Z ⟶ (basedPaths Y).right}
    (h : a ≫ basedInclusion Y = b ≫ basedInclusion Y) : a = b :=
  (finishPair Y).fiber_ext h

/-- The graph of the constant map at the marked vertex. -/
def fixedEndpoint : Y.right ⟶ Y.right ⊗ Y.right :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ Y.hom)

/-- The square identifying based paths as a pullback of the endpoint fibration. -/
theorem isPullback_basedStart :
    IsPullback (basedInclusion Y) (basedStart Y).right (endpoints Y.right) (fixedEndpoint Y) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, endpoints_fst, fixedEndpoint,
        CartesianMonoidalCategory.lift_fst, Category.comp_id, basedInclusion_start]
    · rw [Category.assoc, Category.assoc, endpoints_snd, basedInclusion_finish, fixedEndpoint,
        CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ Y.hom) SSet.stdSimplex.ext₀
  · intro T a b h _
    exact based_ext Y h
  · intro T a b h
    have h₀ := congrArg (· ≫ fst _ _) h
    have h₁ := congrArg (· ≫ snd _ _) h
    rw [Category.assoc, endpoints_fst, Category.assoc, fixedEndpoint,
      CartesianMonoidalCategory.lift_fst, Category.comp_id] at h₀
    rw [Category.assoc, endpoints_snd, Category.assoc, fixedEndpoint,
      CartesianMonoidalCategory.lift_snd, ← Category.assoc] at h₁
    refine ⟨basedLift Y _ _ h₁, basedLift_inclusion _ _ _ _, ?_⟩
    rw [← basedInclusion_start, basedLift_inclusion_assoc, h₀]

/-- The fibration of paths ending at the chosen vertex, pointed by the constant path. -/
instance basedStart_fibration [SSet.KanComplex Y.right] : Fibration (basedStart Y).right :=
  fibration_of_isPullback (isPullback_basedStart Y)

end EtaleHomotopy.SimplicialPath

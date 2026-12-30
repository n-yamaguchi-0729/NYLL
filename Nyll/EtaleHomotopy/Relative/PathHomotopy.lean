/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathFunctor
public import Nyll.EtaleHomotopy.Relative.PathCylinder

/-!
# Homotopies of mapping path squares

A homotopy of squares gives a homotopy on mapping path objects, by
acting on the recorded path pointwise. The compatibility at the initial
endpoint gives the lift, and compatibility at the final endpoint gives
the homotopy of the resulting squares.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedPair.Homotopy

open SimplicialPath

variable {A B : PointedPair.{u}} {a b : A ⟶ B} (H : Homotopy a b)

/-- Compatibility for lifting the pair of homotopies into the mapping path object. -/
theorem path_condition :
    (A.pathFst ▷ Δ[1] ≫ H.source.hom.h) ≫ B.hom.right =
      (A.pathSnd ▷ Δ[1] ≫ cylinder H.target.hom.h) ≫ start B.right.right := by
  rw [Category.assoc, H.w, ← Category.assoc, ← comp_whiskerRight, A.path_condition,
    comp_whiskerRight, Category.assoc, Category.assoc, cylinder_start]

/-- The induced cylinder on the two mapping path objects. -/
def pathCylinder : A.mappingPath.right ⊗ Δ[1] ⟶ B.mappingPath.right :=
  B.pathLift _ _ H.path_condition

@[reassoc]
theorem pathCylinder_fst :
    H.pathCylinder ≫ B.pathFst = A.pathFst ▷ Δ[1] ≫ H.source.hom.h :=
  B.pathLift_fst _ _ _

@[reassoc]
theorem pathCylinder_snd :
    H.pathCylinder ≫ B.pathSnd = A.pathSnd ▷ Δ[1] ≫ cylinder H.target.hom.h :=
  B.pathLift_snd _ _ _

/-- Homotopy of the induced maps on the sources. -/
def mappingPath : PointedSSet.Homotopy (pathMap a) (pathMap b) where
  hom :=
    { h := H.pathCylinder
      h₀ := by
        change SSet.ι₀ ≫ H.pathCylinder = (pathMap a).right
        apply B.path_ext
        · rw [Category.assoc, pathCylinder_fst, SSet.ι₀_comp_assoc, H.source.hom.h₀, pathMap_fst]
        · rw [Category.assoc, pathCylinder_snd, SSet.ι₀_comp_assoc, zero_cylinder,
            H.target.hom.h₀, pathMap_snd]
      h₁ := by
        change SSet.ι₁ ≫ H.pathCylinder = (pathMap b).right
        apply B.path_ext
        · rw [Category.assoc, pathCylinder_fst, SSet.ι₁_comp_assoc, H.source.hom.h₁, pathMap_fst]
        · rw [Category.assoc, pathCylinder_snd, SSet.ι₁_comp_assoc, one_cylinder,
            H.target.hom.h₁, pathMap_snd]
      rel := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
        exact False.elim z.1.property }
  marked := by
    change A.mappingPath.hom ▷ Δ[1] ≫ H.pathCylinder = _
    apply B.path_ext
    · rw [Category.assoc, pathCylinder_fst, ← Category.assoc, ← comp_whiskerRight,
        mappingPath_fst, H.source.marked, Category.assoc, mappingPath_fst]
    · rw [Category.assoc, pathCylinder_snd, ← Category.assoc, ← comp_whiskerRight,
        mappingPath_snd, comp_whiskerRight, Category.assoc, constant_cylinder,
        ← Category.assoc, H.target.marked, Category.assoc, Category.assoc, mappingPath_snd]

/-- Homotopy of the induced squares over the original homotopy of the targets. -/
def pathPair : Homotopy (pathSquare a) (pathSquare b) where
  source := H.mappingPath
  target := H.target
  w := by
    change H.pathCylinder ≫ B.pathSnd ≫ finish B.right.right =
      (A.pathSnd ≫ finish A.right.right) ▷ Δ[1] ≫ H.target.hom.h
    rw [pathCylinder_snd_assoc, cylinder_finish, comp_whiskerRight, Category.assoc]

end EtaleHomotopy.PointedPair.Homotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Pairs
public import Nyll.EtaleHomotopy.Relative.PathMap

/-!
# The pointed mapping path factorization

Replace an arrow by the map evaluating at the final endpoint of a
path that starts at the image of a point of the source. The constant
paths include the old source, and projection forgets the path.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedPair

open SimplicialPath

variable (A : PointedPair.{u})

/-- Source enlarged by paths starting over its image. -/
def mappingPath : PointedSSet.{u} :=
  Under.mk (pullback.lift A.left.hom (A.right.hom ≫ constant A.right.right)
    (show A.left.hom ≫ A.hom.right =
        (A.right.hom ≫ constant A.right.right) ≫ start A.right.right by
      rw [Under.w, Category.assoc, constant_start, Category.comp_id]))

/-- Projection to the original source. -/
def pathFst : A.mappingPath.right ⟶ A.left.right :=
  pullback.fst A.hom.right (start A.right.right)

/-- The path coordinate. -/
def pathSnd : A.mappingPath.right ⟶ paths A.right.right :=
  pullback.snd A.hom.right (start A.right.right)

@[reassoc]
theorem path_condition : A.pathFst ≫ A.hom.right = A.pathSnd ≫ start A.right.right :=
  pullback.condition

@[reassoc]
theorem mappingPath_fst : A.mappingPath.hom ≫ A.pathFst = A.left.hom :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem mappingPath_snd : A.mappingPath.hom ≫ A.pathSnd = A.right.hom ≫ constant A.right.right :=
  pullback.lift_snd _ _ _

/-- The two coordinates determine a map to the mapping path object. -/
theorem path_ext {Z : SSet.{u}} {a b : Z ⟶ A.mappingPath.right}
    (h : a ≫ A.pathFst = b ≫ A.pathFst) (k : a ≫ A.pathSnd = b ≫ A.pathSnd) : a = b :=
  pullback.hom_ext h k

/-- A point and a path starting at its image determine a point of the factorization. -/
def pathLift {Z : SSet.{u}} (s : Z ⟶ A.left.right) (p : Z ⟶ paths A.right.right)
    (h : s ≫ A.hom.right = p ≫ start A.right.right) : Z ⟶ A.mappingPath.right :=
  pullback.lift s p h

@[reassoc]
theorem pathLift_fst {Z : SSet.{u}} (s : Z ⟶ A.left.right) (p : Z ⟶ paths A.right.right)
    (h : s ≫ A.hom.right = p ≫ start A.right.right) :
    A.pathLift s p h ≫ A.pathFst = s :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pathLift_snd {Z : SSet.{u}} (s : Z ⟶ A.left.right) (p : Z ⟶ paths A.right.right)
    (h : s ≫ A.hom.right = p ≫ start A.right.right) :
    A.pathLift s p h ≫ A.pathSnd = p :=
  pullback.lift_snd _ _ _

/-- The final endpoint of the recorded path. -/
def pathEvaluation : A.mappingPath ⟶ A.right :=
  Under.homMk (A.pathSnd ≫ finish A.right.right) (by
    rw [← Category.assoc, mappingPath_snd, Category.assoc, constant_finish, Category.comp_id])

/-- Forget the recorded path. -/
def pathProjection : A.mappingPath ⟶ A.left :=
  Under.homMk A.pathFst A.mappingPath_fst

/-- Assign the constant path at the image of each point. -/
def pathSection : A.left ⟶ A.mappingPath :=
  Under.homMk (A.pathLift (𝟙 _) (A.hom.right ≫ constant A.right.right) (by
    rw [Category.id_comp, Category.assoc, constant_start, Category.comp_id])) (by
      apply A.path_ext
      · rw [Category.assoc, pathLift_fst, Category.comp_id, mappingPath_fst]
      · rw [Category.assoc, pathLift_snd, ← Category.assoc, Under.w, mappingPath_snd])

@[reassoc]
theorem pathSection_fst : A.pathSection.right ≫ A.pathFst = 𝟙 _ := A.pathLift_fst _ _ _

@[reassoc]
theorem pathSection_snd :
    A.pathSection.right ≫ A.pathSnd = A.hom.right ≫ constant A.right.right :=
  A.pathLift_snd _ _ _

@[reassoc]
theorem pathSection_projection : A.pathSection ≫ A.pathProjection = 𝟙 _ :=
  Under.UnderMorphism.ext A.pathSection_fst

@[reassoc]
theorem pathSection_evaluation : A.pathSection ≫ A.pathEvaluation = A.hom := by
  apply Under.UnderMorphism.ext
  change A.pathSection.right ≫ A.pathSnd ≫ finish A.right.right = _
  rw [pathSection_snd_assoc, constant_finish, Category.comp_id]

/-- The mapping path arrow. -/
def pathPair : PointedPair.{u} := Arrow.mk A.pathEvaluation

/-- Constant paths give a morphism of pairs over the identity. -/
def toPathPair : A ⟶ A.pathPair :=
  Arrow.homMk A.pathSection (𝟙 A.right) (A.pathSection_evaluation.trans (Category.comp_id _).symm)

end EtaleHomotopy.PointedPair

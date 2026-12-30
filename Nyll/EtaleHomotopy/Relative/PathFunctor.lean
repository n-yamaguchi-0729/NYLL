/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MappingPath

/-!
# Functoriality of the pointed mapping path construction

Each commuting square induces a morphism on mapping path objects.
The two natural maps to and from the original source are compatible
with these morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.PointedPair

open SimplicialPath

variable {A B C : PointedPair.{u}}

/-- Apply a square to the point and its path. -/
def pathMap (a : A ⟶ B) : A.mappingPath ⟶ B.mappingPath :=
  Under.homMk (B.pathLift (A.pathFst ≫ a.left.right)
    (A.pathSnd ≫ SimplicialPath.map a.right.right) (by
      rw [Category.assoc, PointedPair.w, A.path_condition_assoc, Category.assoc, map_start])) (by
    apply B.path_ext
    · rw [Category.assoc, pathLift_fst, mappingPath_fst_assoc, Under.w, mappingPath_fst]
    · rw [Category.assoc, pathLift_snd, mappingPath_snd_assoc, constant_map, ← Category.assoc,
        Under.w, mappingPath_snd])

@[reassoc]
theorem pathMap_fst (a : A ⟶ B) :
    (pathMap a).right ≫ B.pathFst = A.pathFst ≫ a.left.right :=
  B.pathLift_fst _ _ _

@[reassoc]
theorem pathMap_snd (a : A ⟶ B) :
    (pathMap a).right ≫ B.pathSnd = A.pathSnd ≫ SimplicialPath.map a.right.right :=
  B.pathLift_snd _ _ _

@[reassoc]
theorem pathMap_projection (a : A ⟶ B) :
    pathMap a ≫ B.pathProjection = A.pathProjection ≫ a.left :=
  Under.UnderMorphism.ext (pathMap_fst a)

@[reassoc]
theorem pathMap_evaluation (a : A ⟶ B) :
    pathMap a ≫ B.pathEvaluation = A.pathEvaluation ≫ a.right := by
  apply Under.UnderMorphism.ext
  change (pathMap a).right ≫ B.pathSnd ≫ finish B.right.right =
    (A.pathSnd ≫ finish A.right.right) ≫ a.right.right
  rw [pathMap_snd_assoc, map_finish, Category.assoc]

@[reassoc]
theorem pathSection_naturality (a : A ⟶ B) :
    a.left ≫ B.pathSection = A.pathSection ≫ pathMap a := by
  apply Under.UnderMorphism.ext
  apply B.path_ext
  · change (a.left.right ≫ B.pathSection.right) ≫ B.pathFst =
      (A.pathSection.right ≫ (pathMap a).right) ≫ B.pathFst
    rw [Category.assoc, pathSection_fst, Category.assoc, pathMap_fst, pathSection_fst_assoc,
      Category.comp_id]
  · change (a.left.right ≫ B.pathSection.right) ≫ B.pathSnd =
      (A.pathSection.right ≫ (pathMap a).right) ≫ B.pathSnd
    rw [Category.assoc, pathSection_snd, Category.assoc, pathMap_snd, pathSection_snd_assoc,
      constant_map, PointedPair.w_assoc]

theorem pathMap_id (A : PointedPair.{u}) : pathMap (𝟙 A) = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  apply A.path_ext
  · rw [pathMap_fst]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [pathMap_snd]
    change A.pathSnd ≫ SimplicialPath.map (𝟙 A.right.right) = 𝟙 _ ≫ A.pathSnd
    rw [SimplicialPath.map_id, Category.comp_id, Category.id_comp]

theorem pathMap_comp (a : A ⟶ B) (b : B ⟶ C) :
    pathMap (a ≫ b) = pathMap a ≫ pathMap b := by
  apply Under.UnderMorphism.ext
  apply C.path_ext
  · change (pathMap (a ≫ b)).right ≫ C.pathFst =
      ((pathMap a).right ≫ (pathMap b).right) ≫ C.pathFst
    rw [pathMap_fst, Category.assoc, pathMap_fst, pathMap_fst_assoc]
    rfl
  · change (pathMap (a ≫ b)).right ≫ C.pathSnd =
      ((pathMap a).right ≫ (pathMap b).right) ≫ C.pathSnd
    rw [pathMap_snd, Category.assoc, pathMap_snd, pathMap_snd_assoc]
    exact congrArg (A.pathSnd ≫ ·) (SimplicialPath.map_comp a.right.right b.right.right)

/-- The mapping path square is over the original map of targets. -/
def pathSquare (a : A ⟶ B) : A.pathPair ⟶ B.pathPair :=
  Arrow.homMk (pathMap a) a.right (pathMap_evaluation a)

/-- The mapping path construction as a functor on pointed simplicial pairs. -/
def pathPairs : PointedPair.{u} ⥤ PointedPair.{u} where
  obj A := A.pathPair
  map a := pathSquare a
  map_id A := Arrow.hom_ext _ _ (pathMap_id A) rfl
  map_comp a b := Arrow.hom_ext _ _ (pathMap_comp a b) rfl

/-- The constant path construction as a natural transformation of pairs. -/
def toPathPairs : 𝟭 PointedPair.{u} ⟶ pathPairs where
  app A := A.toPathPair
  naturality _ _ a := Arrow.hom_ext _ _ (pathSection_naturality a)
    ((Category.comp_id a.right).trans (Category.id_comp a.right).symm)

end EtaleHomotopy.PointedPair

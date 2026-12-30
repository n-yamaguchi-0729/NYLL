/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.BasedRetraction

/-!
# The ordinary fiber of the mapping path pair

The fiber of evaluation at one is exactly the pullback of the based
path fibration. This description works even if the original source is
not Kan, since only the target needs to be fibrant.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EtaleHomotopy.PointedPair

open SimplicialPath

variable (A : PointedPair.{u})

/-- Forget the endpoint restriction on the path. -/
def pathFiberInclusion : A.pathPair.naiveFiber.right ⟶ A.mappingPath.right :=
  A.pathPair.fiberFst

/-- Two maps to the mapping path fiber agree if they agree in the mapping path object. -/
theorem pathFiber_ext {T : SSet.{u}} {a b : T ⟶ A.pathPair.naiveFiber.right}
    (h : a ≫ A.pathFiberInclusion = b ≫ A.pathFiberInclusion) : a = b :=
  A.pathPair.fiber_ext h

/-- Restrict the mapping path object to the marked terminal endpoint. -/
theorem exists_pathFiber_lift {T : SSet.{u}} (l : T ⟶ A.mappingPath.right)
    (p : T ⟶ Δ[0]) (h : l ≫ A.pathSnd ≫ finish A.right.right = p ≫ A.right.hom) :
    ∃ g : T ⟶ A.pathPair.naiveFiber.right, g ≫ A.pathFiberInclusion = l :=
  ⟨A.pathPair.liftToFiber l p h, A.pathPair.liftToFiber_fst l p h⟩

/-- The recorded path in the ordinary fiber ends at the distinguished vertex. -/
theorem pathFiber_condition :
    (A.pathFiberInclusion ≫ A.pathSnd) ≫ finish A.right.right =
      A.pathPair.fiberSnd ≫ A.right.hom := by
  rw [Category.assoc]
  exact A.pathPair.fiber_condition

/-- The based path recorded by a point of the mapping path fiber. -/
def pathFiberSnd : A.pathPair.naiveFiber.right ⟶ (basedPaths A.right).right :=
  basedLift A.right _ _ A.pathFiber_condition

@[reassoc]
theorem pathFiberSnd_inclusion :
    A.pathFiberSnd ≫ basedInclusion A.right = A.pathFiberInclusion ≫ A.pathSnd :=
  basedLift_inclusion _ _ _ _

/-- The original point recorded by the mapping path fiber. -/
def pathFiberFst : A.pathPair.naiveFiber.right ⟶ A.left.right :=
  A.pathFiberInclusion ≫ A.pathFst

/-- The ordinary fiber of the path factorization has the universal property
of the pullback of the based path fibration. -/
theorem isPullback_pathFiber :
    IsPullback A.pathFiberSnd A.pathFiberFst (basedStart A.right).right A.hom.right := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← basedInclusion_start, pathFiberSnd_inclusion_assoc, pathFiberFst, Category.assoc,
      A.path_condition]
  · intro T a b hs hf
    apply A.pathFiber_ext
    apply A.path_ext
    · rw [Category.assoc, Category.assoc]
      exact hf
    · rw [Category.assoc, Category.assoc, ← pathFiberSnd_inclusion, ← Category.assoc, hs,
        Category.assoc]
  · intro T p s h
    have hp : s ≫ A.hom.right = (p ≫ basedInclusion A.right) ≫ start A.right.right := by
      rw [Category.assoc, basedInclusion_start, h]
    let l := A.pathLift s (p ≫ basedInclusion A.right) hp
    have hl : l ≫ A.pathSnd ≫ finish A.right.right = (p ≫ basedVertex A.right) ≫ A.right.hom := by
      change A.pathLift s _ hp ≫ A.pathSnd ≫ finish A.right.right =
        (p ≫ basedVertex A.right) ≫ A.right.hom
      rw [pathLift_snd_assoc, Category.assoc, basedInclusion_finish, Category.assoc]
    obtain ⟨g, hg⟩ := A.exists_pathFiber_lift _ _ hl
    refine ⟨g, ?_, ?_⟩
    · apply based_ext A.right
      rw [Category.assoc, pathFiberSnd_inclusion, ← Category.assoc, hg]
      exact A.pathLift_snd _ _ hp
    · rw [pathFiberFst, ← Category.assoc, hg]
      exact A.pathLift_fst _ _ hp

/-- The projection from the mapping path fiber to the original source is a
Kan fibration as soon as the target is Kan. -/
instance pathFiberFst_fibration [SSet.KanComplex A.right.right] :
    Fibration A.pathFiberFst :=
  fibration_of_isPullback A.isPullback_pathFiber

end EtaleHomotopy.PointedPair

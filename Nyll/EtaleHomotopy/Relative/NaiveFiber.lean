/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Pairs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The ordinary fiber of a pointed simplicial map

The naive fiber is the pullback along the specified vertex. It is
functorial on strictly commuting pointed squares, and its map to the
source is natural.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedPair

variable (A : PointedPair.{u})

/-- The ordinary fiber over the distinguished vertex, pointed by the
distinguished vertex of the source. -/
def naiveFiber : PointedSSet.{u} :=
  Under.mk (pullback.lift A.left.hom (𝟙 Δ[0])
    (show A.left.hom ≫ A.hom.right = 𝟙 Δ[0] ≫ A.right.hom from
      (Under.w A.hom).trans (Category.id_comp _).symm))

/-- The underlying simplicial map from the fiber to the source. -/
def fiberFst : A.naiveFiber.right ⟶ A.left.right :=
  pullback.fst A.hom.right A.right.hom

/-- The unique map to the marked vertex. -/
def fiberSnd : A.naiveFiber.right ⟶ Δ[0] :=
  pullback.snd A.hom.right A.right.hom

@[reassoc]
theorem fiber_condition :
    A.fiberFst ≫ A.hom.right = A.fiberSnd ≫ A.right.hom :=
  pullback.condition

@[reassoc]
theorem naiveFiber_point :
    A.naiveFiber.hom ≫ A.fiberFst = A.left.hom :=
  pullback.lift_fst _ _ _

/-- The pointed inclusion of the fiber. -/
def fiberInclusion : A.naiveFiber ⟶ A.left :=
  Under.homMk A.fiberFst A.naiveFiber_point

/-- Maps to a fiber are determined by their source projection. -/
theorem fiber_ext {Z : SSet.{u}} {a b : Z ⟶ A.naiveFiber.right}
    (h : a ≫ A.fiberFst = b ≫ A.fiberFst) : a = b :=
  pullback.hom_ext h SSet.stdSimplex.ext₀

/-- The universal morphism into the underlying simplicial fiber. -/
def liftToFiber {Z : SSet.{u}} (a : Z ⟶ A.left.right) (p : Z ⟶ Δ[0])
    (h : a ≫ A.hom.right = p ≫ A.right.hom) : Z ⟶ A.naiveFiber.right :=
  pullback.lift a p h

@[reassoc]
theorem liftToFiber_fst {Z : SSet.{u}} (a : Z ⟶ A.left.right) (p : Z ⟶ Δ[0])
    (h : a ≫ A.hom.right = p ≫ A.right.hom) :
    A.liftToFiber a p h ≫ A.fiberFst = a :=
  pullback.lift_fst _ _ _

/-- The pointed universal morphism. -/
def fiberLift {Z : PointedSSet.{u}} (a : Z ⟶ A.left) (p : Z.right ⟶ Δ[0])
    (h : a.right ≫ A.hom.right = p ≫ A.right.hom) : Z ⟶ A.naiveFiber :=
  Under.homMk (A.liftToFiber a.right p h) (by
    apply A.fiber_ext
    rw [Category.assoc, liftToFiber_fst, naiveFiber_point, Under.w])

@[reassoc]
theorem fiberLift_fst {Z : PointedSSet.{u}} (a : Z ⟶ A.left) (p : Z.right ⟶ Δ[0])
    (h : a.right ≫ A.hom.right = p ≫ A.right.hom) :
    (A.fiberLift a p h).right ≫ A.fiberFst = a.right :=
  A.liftToFiber_fst a.right p h

@[reassoc]
theorem fiberLift_inclusion {Z : PointedSSet.{u}} (a : Z ⟶ A.left) (p : Z.right ⟶ Δ[0])
    (h : a.right ≫ A.hom.right = p ≫ A.right.hom) :
    A.fiberLift a p h ≫ A.fiberInclusion = a :=
  Under.UnderMorphism.ext (A.fiberLift_fst a p h)

variable {A} {B C : PointedPair.{u}}

/-- A square induces a map on the ordinary fibers. -/
def fiberMap (a : A ⟶ B) : A.naiveFiber ⟶ B.naiveFiber :=
  B.fiberLift (A.fiberInclusion ≫ a.left) A.fiberSnd (by
    change (A.fiberFst ≫ a.left.right) ≫ B.hom.right = _
    rw [Category.assoc, w, fiber_condition_assoc, Under.w])

@[reassoc]
theorem fiberMap_fst (a : A ⟶ B) :
    (fiberMap a).right ≫ B.fiberFst = A.fiberFst ≫ a.left.right :=
  B.fiberLift_fst _ _ _

@[reassoc]
theorem fiberMap_inclusion (a : A ⟶ B) :
    fiberMap a ≫ B.fiberInclusion = A.fiberInclusion ≫ a.left :=
  B.fiberLift_inclusion _ _ _

/-- The functor taking the ordinary pointed fiber. -/
def fibers : PointedPair.{u} ⥤ PointedSSet.{u} where
  obj A := A.naiveFiber
  map a := fiberMap a
  map_id A := by
    apply Under.UnderMorphism.ext
    apply A.fiber_ext
    rw [fiberMap_fst]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {A B C} a b := by
    apply Under.UnderMorphism.ext
    apply C.fiber_ext
    change (fiberMap (a ≫ b)).right ≫ C.fiberFst =
      ((fiberMap a).right ≫ (fiberMap b).right) ≫ C.fiberFst
    rw [fiberMap_fst, Category.assoc, fiberMap_fst, fiberMap_fst_assoc]
    rfl

end EtaleHomotopy.PointedPair

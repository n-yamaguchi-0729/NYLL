/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.NaiveFiber

/-!
# Homotopies on the naive fibers

The target homotopy fixes the distinguished point at all times.
Consequently the source homotopy induces a pointed homotopy on the
strict pullbacks, and the ordinary fiber descends to pairs up to
homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace PointedPair.Homotopy

variable {A B : PointedPair.{u}} {a b : A ⟶ B} (H : Homotopy a b)

/-- A homotopy of pairs stays over the marked vertex when restricted to the fiber. -/
theorem fiber_condition :
    (A.fiberFst ▷ Δ[1] ≫ H.source.hom.h) ≫ B.hom.right =
      (A.fiberSnd ▷ Δ[1] ≫ fst Δ[0] Δ[1]) ≫ B.right.hom := by
  rw [Category.assoc, H.w, ← Category.assoc, ← comp_whiskerRight,
    A.fiber_condition, comp_whiskerRight, Category.assoc, H.target.marked, Category.assoc]

/-- The induced cylinder map on the fibers. -/
def fiberCylinder : A.naiveFiber.right ⊗ Δ[1] ⟶ B.naiveFiber.right :=
  B.liftToFiber _ _ H.fiber_condition

@[reassoc]
theorem fiberCylinder_fst :
    H.fiberCylinder ≫ B.fiberFst = A.fiberFst ▷ Δ[1] ≫ H.source.hom.h :=
  B.liftToFiber_fst _ _ H.fiber_condition

/-- The induced homotopy of the pointed fiber maps. -/
def fiber : PointedSSet.Homotopy (fiberMap a) (fiberMap b) where
  hom :=
    { h := H.fiberCylinder
      h₀ := by
        apply B.fiber_ext
        rw [Category.assoc, fiberCylinder_fst, SSet.ι₀_comp_assoc, H.source.hom.h₀]
        exact (fiberMap_fst a).symm
      h₁ := by
        apply B.fiber_ext
        rw [Category.assoc, fiberCylinder_fst, SSet.ι₁_comp_assoc, H.source.hom.h₁]
        exact (fiberMap_fst b).symm
      rel := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact False.elim x.1.property }
  marked := by
    change A.naiveFiber.hom ▷ Δ[1] ≫ H.fiberCylinder = _
    apply B.fiber_ext
    rw [Category.assoc, fiberCylinder_fst, Category.assoc, B.naiveFiber_point, ← Category.assoc,
      ← comp_whiskerRight, A.naiveFiber_point, H.source.marked]

end PointedPair.Homotopy

namespace PairHomotopyCategory

/-- The naive fiber functor, with values in pointed homotopy types. -/
def naiveFiber : PairHomotopyCategory.{u} ⥤ HoPointedSSet.{u} :=
  CategoryTheory.Quotient.lift _ (PointedPair.fibers ⋙ pointedHomotopyType)
    (fun _ _ _ _ h => h.some.fiber.map_eq)

/-- The natural inclusion of the naive fiber into the source. -/
def fiberInclusion : naiveFiber.{u} ⟶ source.{u} where
  app A := pointedHomotopyType.map A.as.fiberInclusion
  naturality A B a := by
    obtain ⟨c, rfl⟩ := quotient.map_surjective (X := A.as) (Y := B.as) a
    change pointedHomotopyType.map (PointedPair.fiberMap c) ≫
      pointedHomotopyType.map B.as.fiberInclusion =
        pointedHomotopyType.map A.as.fiberInclusion ≫ pointedHomotopyType.map c.left
    rw [← Functor.map_comp, ← Functor.map_comp, PointedPair.fiberMap_inclusion]

end PairHomotopyCategory

end EtaleHomotopy

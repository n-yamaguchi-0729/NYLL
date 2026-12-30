/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricFunctor
public import Nyll.EtaleHomotopy.Relative.HomotopyCategory

/-!
# Geometric stages on homotopy classes

A pointed homotopy of pairs restricts along the distinguished simplicial
point on the target. Its source part therefore induces a pointed homotopy
on the hypercovers of the geometric fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace RelativeHypercover.Homotopy

variable {U V : RelativeHypercover x f} {a b : U ⟶ V} (H : Homotopy a b)

/-- The restriction of a simplex of the homotopy to the geometric stage. -/
def geometricApp (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    U.geometricCover.obj n trivial ⟶ V.geometricCover.obj n trivial :=
  (V.isPullback_geometric n).lift (U.geometricCover.π n trivial ≫ fiberProj x f)
    (U.geometricProjection.app n trivial ≫ H.source.hom.app n d) (by
      rw [Category.assoc, Category.assoc, H.w, geometric_condition_assoc, H.target.marked])

@[reassoc]
theorem geometricApp_projection (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    H.geometricApp n d ≫ V.geometricProjection.app n trivial =
      U.geometricProjection.app n trivial ≫ H.source.hom.app n d :=
  IsPullback.lift_snd _ _ _ _

@[reassoc]
theorem geometricApp_π (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    H.geometricApp n d ≫ V.geometricCover.π n trivial = U.geometricCover.π n trivial := by
  apply pullback.hom_ext
  · change (H.geometricApp n d ≫ V.geometricCover.π n trivial) ≫ fiberIncl x f =
      U.geometricCover.π n trivial ≫ fiberIncl x f
    rw [Category.assoc, ← V.geometricProjection.w, geometricApp_projection_assoc, H.source.hom.w,
      Category.comp_id, U.geometricProjection.w]
  · rw [Category.assoc]
    exact IsPullback.lift_fst _ _ _ _

/-- The homotopy respects simplex operators. -/
theorem geometricApp_naturality {m n : ℕ} (c : ⦋m⦌ ⟶ ⦋n⦌) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    U.geometricCover.map c trivial trivial ≫ H.geometricApp m (c ≫ d) =
      H.geometricApp n d ≫ V.geometricCover.map c trivial trivial := by
  apply (V.isPullback_geometric m).hom_ext
  · rw [Category.assoc, Category.assoc, geometricApp_π_assoc, EtaleDiagram.map_π_assoc,
      EtaleDiagram.map_π_assoc, geometricApp_π_assoc]
  · rw [Category.assoc, Category.assoc, geometricApp_projection,
      U.geometricProjection.naturality_assoc, H.source.hom.naturality,
      V.geometricProjection.naturality, geometricApp_projection_assoc]

/-- An endpoint of the original homotopy determines the endpoint of the restriction. -/
theorem geometricApp_endpoint (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) (c : U ⟶ V)
    (h : H.source.hom.app n d = c.source.map.down.app n trivial) :
    H.geometricApp n d = (geometricMap c).app n trivial := by
  apply (V.isPullback_geometric n).hom_ext
  · rw [geometricApp_π_assoc, geometricMap_π_assoc]
  · rw [geometricApp_projection, h, geometricMap_projection]

/-- The restricted homotopy is constant on the marked simplices of the fiber. -/
theorem geometricApp_marked (n : ℕ) (d : ⦋n⦌ ⟶ ⦋1⦌) :
    U.geometricStage.markedSimplex n ≫ H.geometricApp n d = V.geometricStage.markedSimplex n := by
  let c := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  change (U.geometricLift ≫ U.geometricCover.map c trivial trivial) ≫ H.geometricApp n d =
    V.geometricLift ≫ V.geometricCover.map c trivial trivial
  apply (V.isPullback_geometric n).hom_ext
  · rw [Category.assoc, geometricApp_π_assoc, Category.assoc, Category.assoc,
      EtaleDiagram.map_π_assoc, EtaleDiagram.map_π_assoc]
    exact (IsPullback.lift_fst _ _ _ _).trans (IsPullback.lift_fst _ _ _ _).symm
  · rw [Category.assoc, geometricApp_projection, Category.assoc, Category.assoc,
      U.geometricProjection.naturality_assoc, V.geometricProjection.naturality,
      geometricLift_projection_assoc, geometricLift_projection_assoc]
    exact (Category.assoc _ _ _).symm.trans (H.source.marked n d)

/-- A homotopy of pairs gives a homotopy of special maps on the geometric stages. -/
def geometric :
    SpecialHypercover.Homotopy (geometricRefinement a) (geometricRefinement b) where
  hom :=
    { app := H.geometricApp
      w := fun n d => (H.geometricApp_π n d).trans (Category.comp_id _).symm
      naturality := H.geometricApp_naturality
      zero := fun n => H.geometricApp_endpoint n _ a (H.source.hom.zero n)
      one := fun n => H.geometricApp_endpoint n _ b (H.source.hom.one n) }
  marked := H.geometricApp_marked

end RelativeHypercover.Homotopy

/-- The functor from the relative homotopy category to hypercovers of the fiber. -/
def RelativeHR.geometric (x : T ⟶ X) (f : X ⟶ Y) :
    RelativeHR x f ⥤ SpecialHR (RelativeHypercover.fiberPoint x f) :=
  CategoryTheory.Quotient.lift _
    (RelativeHypercover.geometricFunctor x f ⋙ SpecialHR.quotient _)
    (fun _ _ _ _ h => CategoryTheory.Quotient.sound _ ⟨h.some.geometric⟩)

end EtaleHomotopy

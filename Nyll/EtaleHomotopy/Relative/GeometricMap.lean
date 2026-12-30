/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricStage

/-!
# Functoriality of the geometric fiber stage

A map into the source hypercover whose image in the target is the
specified marked simplex factors uniquely through the geometric
stage. A relative refinement induces such a factorization.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  (U : RelativeHypercover x f)

@[reassoc]
theorem geometric_condition (n : ℕ) :
    U.geometricProjection.app n trivial ≫ U.map.app n trivial =
      U.geometricCover.π n trivial ≫ fiberProj x f ≫ U.target.markedSimplex n :=
  (U.isPullback_geometric n).w.symm.trans (Category.assoc _ _ _)

section Lift

variable {B : Hypercover (fiberBase x f)} (a : B.Hom U.source.cover (fiberIncl x f))
  (h : ∀ n, a.app n trivial ≫ U.map.app n trivial =
    B.π n trivial ≫ fiberProj x f ≫ U.target.markedSimplex n)

include h in
/-- The same compatibility viewed in the target hypercover over the source scheme. -/
theorem lift_geometric_condition (n : ℕ) :
    B.π n trivial ≫ (toPullMark x f U.target).app n trivial =
      a.app n trivial ≫ U.comparisonMap.app n trivial := by
  apply (Hypercover.isPullback_pullMap f U.target.cover n).hom_ext
  · erw [Category.assoc, Category.assoc, toPullMark_π, U.comparisonMap.w, Category.comp_id, a.w]
  · erw [Category.assoc, Category.assoc, toPullMark_pullMap, comparisonMap,
      Hypercover.intoPull_pullMap, h]

/-- The induced morphism to the hypercover of the geometric fiber. -/
def liftGeometric : B.Hom U.geometricCover (𝟙 (fiberBase x f)) :=
  EtaleDiagram.fiberLift (toPullMark x f U.target) U.comparisonMap B.toBase a
    (fun n _ => U.lift_geometric_condition a h n)

@[reassoc]
theorem liftGeometric_projection (n : ℕ) :
    (U.liftGeometric a h).app n trivial ≫ U.geometricProjection.app n trivial =
      a.app n trivial := by
  unfold liftGeometric geometricProjection
  erw [EtaleDiagram.fiberLift_snd]

/-- The map of the source hypercovers determines a morphism to the geometric stage. -/
theorem geometric_ext {r s : B.Hom U.geometricCover (𝟙 (fiberBase x f))}
    (he : ∀ n, r.app n trivial ≫ U.geometricProjection.app n trivial =
      s.app n trivial ≫ U.geometricProjection.app n trivial) : r = s := by
  refine EtaleDiagram.Hom.ext (funext fun n => funext fun hn => ?_)
  apply (U.isPullback_geometric n).hom_ext
  · rw [r.w_assoc, s.w_assoc]
  · exact he n

end Lift

variable {U} {V : RelativeHypercover x f} (a : U ⟶ V)

/-- The morphism on geometric stages of a relative refinement. -/
def geometricMap : U.geometricCover.Hom V.geometricCover (𝟙 (fiberBase x f)) :=
  V.liftGeometric (B := U.geometricCover)
    ((U.geometricProjection.comp a.source.map.down).changeBase (Category.comp_id _)) (by
      intro n
      change (U.geometricProjection.app n trivial ≫ a.source.map.down.app n trivial) ≫
        V.map.app n trivial = _
      rw [Category.assoc, a.square.w, geometric_condition_assoc,
        SpecialHypercover.map_markedSimplex])

@[reassoc]
theorem geometricMap_projection (n : ℕ) :
    (geometricMap a).app n trivial ≫ V.geometricProjection.app n trivial =
      U.geometricProjection.app n trivial ≫ a.source.map.down.app n trivial := by
  unfold geometricMap
  rw [liftGeometric_projection]
  rfl

@[reassoc]
theorem geometricMap_π (n : ℕ) :
    (geometricMap a).app n trivial ≫ V.geometricCover.π n trivial =
      U.geometricCover.π n trivial :=
  ((geometricMap a).w n trivial).trans (Category.comp_id _)

/-- Preservation of the lift on the geometric fiber. -/
theorem geometricMap_lift :
    U.geometricLift ≫ (geometricMap a).app 0 trivial = V.geometricLift := by
  apply (V.isPullback_geometric 0).hom_ext
  · rw [Category.assoc, geometricMap_π_assoc]
    exact (IsPullback.lift_fst _ _ _ _).trans (IsPullback.lift_fst _ _ _ _).symm
  · rw [Category.assoc, geometricMap_projection, U.geometricLift_projection_assoc, a.source.w,
      V.geometricLift_projection]

end EtaleHomotopy.RelativeHypercover

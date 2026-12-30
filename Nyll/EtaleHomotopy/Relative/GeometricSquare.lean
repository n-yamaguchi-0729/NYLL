/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PointedMap
public import Nyll.EtaleHomotopy.Relative.GeometricComparison

/-!
# Compatibility of the geometric comparison with the source

The pointed map represented by the relative diagram is the ordinary
functorial map. For the left square of Friedlander's Proposition 2.2,
both ways from the type of the geometric fiber to the type of the
source have the same representative on every relative stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace RelativeHypercover

/-- The relative structure map as a pointed representative. -/
def structureRepresentative (U : RelativeHypercover x f) : U.source.MapOver U.target f :=
  ⟨U.map, U.w⟩

/-- The geometric projection as a pointed representative over the inclusion. -/
def geometricRepresentative (U : RelativeHypercover x f) :
    U.geometricStage.MapOver U.source (fiberIncl x f) :=
  ⟨U.geometricProjection, U.geometricLift_projection⟩

end RelativeHypercover

namespace RelativeHR

open RelativeHypercover

variable (x f) (t : T)

/-- The target type comparison uses the identity representative. -/
theorem targetIso_hom_app (U : RelativeHR x f) :
    (targetIso x f t).hom.app U = (SpecialHR.proType (x ≫ f) t).stage
      ((SpecialHR.quotient (x ≫ f)).obj U.as.target) (𝟙 (pointedHomotopyType.obj
        (U.as.target.stage t))) :=
  congrArg ((SpecialHR.proType (x ≫ f) t).stage ((SpecialHR.quotient (x ≫ f)).obj U.as.target))
    (Category.id_comp (𝟙 (pointedHomotopyType.obj (U.as.target.stage t))))

/-- The source type comparison uses the identity representative. -/
theorem sourceIso_hom_app (U : RelativeHR x f) :
    (sourceIso x f t).hom.app U = (SpecialHR.proType x t).stage
      ((SpecialHR.quotient x).obj U.as.source) (𝟙 (pointedHomotopyType.obj
        (U.as.source.stage t))) :=
  congrArg ((SpecialHR.proType x t).stage ((SpecialHR.quotient x).obj U.as.source))
    (Category.id_comp (𝟙 (pointedHomotopyType.obj (U.as.source.stage t))))

/-- The map determined by the relative pair is the functorial map of pointed types. -/
theorem proMap_eq :
    proMap x f t = SpecialHR.proMapOver t (rfl : x ≫ f = x ≫ f) := by
  apply (cancel_mono (targetIso x f t).hom).mp
  rw [proMap, Category.assoc]
  erw [Category.assoc _ (targetIso x f t).inv (targetIso x f t).hom,
    Iso.inv_hom_id, Category.comp_id]
  apply Pro.Hom.ext
  intro U
  let a := U.as.structureRepresentative
  have h : (SpecialHR.proMapOver t (rfl : x ≫ f = x ≫ f)).app
      ((SpecialHR.quotient (x ≫ f)).obj U.as.target) = a.asStage t :=
    SpecialHR.proMapOver_app t rfl a
  erw [Pro.comp_app, Pro.comp_app, targetIso_hom_app]
  change (SpecialHR.proType x t).post (pointedHomotopyType.map (a.pointed t))
      ((sourceIso x f t).hom.app U) =
    (SpecialHR.proType x t).post (𝟙 (pointedHomotopyType.obj (U.as.target.stage t)))
      ((SpecialHR.proMapOver t (rfl : x ≫ f = x ≫ f)).app
        ((SpecialHR.quotient (x ≫ f)).obj U.as.target))
  erw [sourceIso_hom_app, Pro.post_id, h, Pro.post_stage, Category.id_comp]
  rfl

/-- The geometric comparison followed by the naive projection is precisely
the map on pointed étale homotopy types induced by the inclusion of the fiber. -/
theorem geometricToNaive_comp [PreconnectedSpace T] :
    geometricToNaive x f t ≫ naiveToSource x f t =
      SpecialHR.proMapOver t (fiberPoint_incl x f) := by
  apply (cancel_mono (sourceIso x f t).hom).mp
  erw [naiveToSource, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Pro.Hom.ext
  intro U
  erw [Pro.comp_app, Pro.comp_app, sourceIso_hom_app]
  change (SpecialHR.proType (fiberPoint x f) t).stage
      ((SpecialHR.quotient (fiberPoint x f)).obj U.as.geometricStage)
      (pointedHomotopyType.map (U.as.toNaive t) ≫
        pointedHomotopyType.map (U.as.pair t).fiberInclusion) =
    (SpecialHR.proType (fiberPoint x f) t).post
      (𝟙 (pointedHomotopyType.obj (U.as.source.stage t)))
      ((SpecialHR.proMapOver t (fiberPoint_incl x f)).app
        ((SpecialHR.quotient x).obj U.as.source))
  erw [← pointedHomotopyType.map_comp, toNaive_inclusion, Pro.post_id]
  exact (SpecialHR.proMapOver_app t (fiberPoint_incl x f) U.as.geometricRepresentative).symm

end RelativeHR

end EtaleHomotopy

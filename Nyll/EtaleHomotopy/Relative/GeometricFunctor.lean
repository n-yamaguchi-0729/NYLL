/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricCorner

/-!
# The functor to hypercovers of the geometric fiber

The covering of the geometric fiber is functorial on actual special
squares. Its structure map to the source intertwines the corresponding
simplicial maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {U V W : RelativeHypercover x f}

/-- The special pointed refinement of geometric stages. -/
def geometricRefinement (a : U ⟶ V) : U.geometricStage ⟶ V.geometricStage :=
  ⟨⟨geometricMap a⟩, isSpecial_geometricMap a, geometricMap_lift a⟩

theorem geometricRefinement_id (U : RelativeHypercover x f) :
    geometricRefinement (𝟙 U) = 𝟙 U.geometricStage := by
  apply SpecialHypercover.Hom.ext
  apply ULift.ext
  apply U.geometric_ext (B := U.geometricCover)
  intro n
  change (geometricMap (𝟙 U)).app n trivial ≫ U.geometricProjection.app n trivial =
    𝟙 _ ≫ U.geometricProjection.app n trivial
  rw [geometricMap_projection, Category.id_comp]
  exact Category.comp_id _

theorem geometricRefinement_comp (a : U ⟶ V) (b : V ⟶ W) :
    geometricRefinement (a ≫ b) = geometricRefinement a ≫ geometricRefinement b := by
  apply SpecialHypercover.Hom.ext
  apply ULift.ext
  apply W.geometric_ext (B := U.geometricCover)
  intro n
  change (geometricMap (a ≫ b)).app n trivial ≫ W.geometricProjection.app n trivial =
    ((geometricMap a).app n trivial ≫ (geometricMap b).app n trivial) ≫
      W.geometricProjection.app n trivial
  rw [geometricMap_projection, Category.assoc, geometricMap_projection,
    geometricMap_projection_assoc]
  rfl

/-- The geometric hypercover attached to a relative hypercover, functorially. -/
def geometricFunctor (x : T ⟶ X) (f : X ⟶ Y) :
    RelativeHypercover x f ⥤ SpecialHypercover (fiberPoint x f) where
  obj U := U.geometricStage
  map a := geometricRefinement a
  map_id := geometricRefinement_id
  map_comp := geometricRefinement_comp

end EtaleHomotopy.RelativeHypercover

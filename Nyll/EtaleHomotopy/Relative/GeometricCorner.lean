/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricMap

/-!
# The geometric stage of a relative refinement

The induced map is obtained by pulling back the corner map of
Definition 1.1. Hence it is itself a special map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {U V : RelativeHypercover x f} (a : U ⟶ V)

/-- The diagram on which the corner map of this refinement lands. -/
abbrev corner : EtaleDiagram X allDegrees := EtaleDiagram.fiberProduct V.map a.target.map.down

/-- The source map to the pullback of the other three corners. -/
abbrev cornerMap : U.source.cover.toEtaleDiagram.Hom (corner a) (𝟙 X) :=
  EtaleDiagram.fiberLift V.map a.target.map.down a.source.map.down U.map a.square.w

/-- The geometric stage over the codomain maps to the corner by the marked
simplices of the new target. -/
def markedCorner : V.geometricCover.toEtaleDiagram.Hom (corner a) (fiberIncl x f) :=
  EtaleDiagram.fiberLift V.map a.target.map.down V.geometricProjection
    ((V.geometricCover.toBase.comp (toMark x f U.target)).changeBase (Category.id_comp _))
    (fun n hn => by
      change V.geometricProjection.app n hn ≫ V.map.app n hn =
        (V.geometricCover.π n hn ≫ fiberProj x f ≫ U.target.markedSimplex n) ≫
          a.target.map.down.app n hn
      rw [geometric_condition, Category.assoc, Category.assoc, SpecialHypercover.map_markedSimplex])

@[reassoc]
theorem markedCorner_fst (n : ℕ) :
    (markedCorner a).app n trivial ≫
      (EtaleDiagram.fiberFst V.map a.target.map.down).app n trivial =
    V.geometricProjection.app n trivial := by
  unfold markedCorner
  rw [EtaleDiagram.fiberLift_fst]

@[reassoc]
theorem markedCorner_snd (n : ℕ) :
    (markedCorner a).app n trivial ≫
      (EtaleDiagram.fiberSnd V.map a.target.map.down).app n trivial =
    (V.geometricCover.π n trivial ≫ fiberProj x f) ≫ U.target.markedSimplex n := by
  unfold markedCorner
  rw [EtaleDiagram.fiberLift_snd]
  exact (Category.assoc _ _ _).symm

/-- The marked section of the corner is a pullback of the new target marking. -/
theorem isPullback_markedCorner (n : ℕ) :
    IsPullback (V.geometricCover.π n trivial ≫ fiberProj x f)
      ((markedCorner a).app n trivial) (U.target.markedSimplex n)
      ((EtaleDiagram.fiberSnd V.map a.target.map.down).app n trivial) := by
  refine IsPullback.of_bot ?_ (markedCorner_snd a n).symm
    (EtaleDiagram.isPullback_fiber V.map a.target.map.down n trivial).flip
  rw [SpecialHypercover.map_markedSimplex, markedCorner_fst]
  exact V.isPullback_geometric n

/-- The induced maps form a commuting square above the corner map. -/
theorem geometricMap_corner (n : ℕ) :
    (geometricMap a).app n trivial ≫ (markedCorner a).app n trivial =
      U.geometricProjection.app n trivial ≫ (cornerMap a).app n trivial := by
  apply (EtaleDiagram.isPullback_fiber V.map a.target.map.down n trivial).hom_ext
  · rw [Category.assoc, Category.assoc, markedCorner_fst, geometricMap_projection,
      cornerMap, EtaleDiagram.fiberLift_fst]
  · rw [Category.assoc, Category.assoc, markedCorner_snd, Category.assoc,
      geometricMap_π_assoc, cornerMap, EtaleDiagram.fiberLift_snd, geometric_condition]

/-- The induced map is degreewise the pullback of the corner map. -/
theorem isPullback_geometricMap (n : ℕ) :
    IsPullback ((geometricMap a).app n trivial) (U.geometricProjection.app n trivial)
      ((markedCorner a).app n trivial) ((cornerMap a).app n trivial) := by
  refine IsPullback.of_right ?_ (geometricMap_corner a n) (isPullback_markedCorner a n)
  rw [geometricMap_π_assoc, cornerMap, EtaleDiagram.fiberLift_snd]
  exact U.isPullback_geometric n

/-- Relative refinement induces a special morphism of hypercovers of the fiber. -/
theorem isSpecial_geometricMap : (geometricMap a).IsSpecial :=
  (Hom.isSpecial_corner a).of_isPullback (b := U.geometricProjection) (ψ := markedCorner a)
    (fun n _ => isPullback_geometricMap a n)

end EtaleHomotopy.RelativeHypercover

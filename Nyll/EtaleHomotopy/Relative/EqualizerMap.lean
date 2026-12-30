/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.SpecialEqualizer
public import Nyll.EtaleHomotopy.Relative.PathSquare

/-!
# Compatibility of the two homotopy equalizers

A parallel pair in the relative category determines a map from its
source homotopy equalizer to its target homotopy equalizer. Lemma 1.3
and the pullback sublemma make the projection a relative refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

open Hypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  {U V : RelativeHypercover x f} (a b : U ⟶ V)

/-- The two pairs intertwine the structure morphisms. -/
@[reassoc]
theorem pair_condition (n : ℕ) :
    (pair V.source.cover V.source.cover a.source.map.down b.source.map.down).app n trivial ≫
        (productMap V.source.cover V.target.cover V.map).app n trivial =
      U.map.app n trivial ≫
        (pair V.target.cover V.target.cover a.target.map.down b.target.map.down).app n trivial :=
  pair_productMap _ _ _ _ _ _ _ U.map (fun m => a.square.w m trivial)
    (fun m => b.square.w m trivial) n

/-- The natural map of the two homotopy equalizers. -/
def equalizerStructure :
    (SpecialHypercover.homotopyEqualizer a.source b.source).cover.Hom
      (SpecialHypercover.homotopyEqualizer a.target b.target).cover f :=
  EtaleDiagram.fiberLift
    (pair V.target.cover V.target.cover a.target.map.down b.target.map.down)
    V.target.cover.pathEndpoints
    (((equalizerMap a.source.map.down b.source.map.down).comp U.map).changeBase
      (Category.id_comp _))
    (((equalizerPath a.source.map.down b.source.map.down).comp V.map.pathMap).changeBase
      (Category.id_comp _)) (by
        intro n hn
        change ((equalizerMap a.source.map.down b.source.map.down).app n hn ≫
            U.map.app n hn) ≫
            (pair V.target.cover V.target.cover a.target.map.down b.target.map.down).app n hn =
          ((equalizerPath a.source.map.down b.source.map.down).app n hn ≫
            V.map.pathMap.app n hn) ≫ V.target.cover.pathEndpoints.app n hn
        rw [Category.assoc, ← pair_condition, equalizer_condition_assoc,
          pathEndpoints_productMap, Category.assoc])

/-- Naturality for the first component of the homotopy equalizer. -/
@[reassoc]
theorem equalizerStructure_fst (n : ℕ) :
    (equalizerStructure a b).app n trivial ≫
        (equalizerMap a.target.map.down b.target.map.down).app n trivial =
      (equalizerMap a.source.map.down b.source.map.down).app n trivial ≫ U.map.app n trivial := by
  unfold equalizerStructure
  erw [EtaleDiagram.fiberLift_fst]
  rfl

/-- Naturality for the path component of the homotopy equalizer. -/
@[reassoc]
theorem equalizerStructure_snd (n : ℕ) :
    (equalizerStructure a b).app n trivial ≫
        (equalizerPath a.target.map.down b.target.map.down).app n trivial =
      (equalizerPath a.source.map.down b.source.map.down).app n trivial ≫
        V.map.pathMap.app n trivial := by
  unfold equalizerStructure
  erw [EtaleDiagram.fiberLift_snd]
  rfl

/-- The projection defines a special square. -/
theorem specialSquare_equalizer :
    EtaleDiagram.IsSpecialSquare (equalizerMap a.source.map.down b.source.map.down)
      (equalizerMap a.target.map.down b.target.map.down) (equalizerStructure a b) U.map :=
  (isSpecialSquare_pathEndpoints V.source.cover V.target.cover V.map V.special).pullback
    (EtaleDiagram.isPullback_fiber
      (pair V.source.cover V.source.cover a.source.map.down b.source.map.down)
      V.source.cover.pathEndpoints)
    (EtaleDiagram.isPullback_fiber
      (pair V.target.cover V.target.cover a.target.map.down b.target.map.down)
      V.target.cover.pathEndpoints)
    (fun n _ => pair_condition a b n) (fun n _ => (equalizerStructure_fst a b n).symm)
    (fun n _ => (equalizerStructure_snd a b n).symm)

end EtaleHomotopy.RelativeHypercover

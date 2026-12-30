/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Type

/-!
# Pointed morphisms over an arbitrary map of schemes

For computing representatives we allow pointed morphisms between
ordinary hypercovers over any base map. The transition maps in the
index category are still required to be special.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.SpecialHypercover

variable {T X Y Z : Scheme.{u}} {x : T ⟶ X} {y : T ⟶ Y} {z : T ⟶ Z}
  {U W : SpecialHypercover x} {V : SpecialHypercover y} {R : SpecialHypercover z}
  {f : X ⟶ Y} {g : Y ⟶ Z}

/-- A pointed map of ordinary hypercovers over `f`. -/
structure MapOver (U : SpecialHypercover x) (V : SpecialHypercover y) (f : X ⟶ Y) where
  /-- The underlying map of augmented diagrams. -/
  map : U.cover.Hom V.cover f
  /-- Its action on the marked vertex. -/
  w : U.lift ≫ map.app 0 trivial = V.lift

namespace MapOver

variable (a : U.MapOver V f)

/-- A base change over a pointed morphism of schemes. -/
def pull (h : x ≫ f = y) (V : SpecialHypercover y) : SpecialHypercover x where
  cover := Hypercover.pull f V.cover
  lift := (Hypercover.isPullback_pullMap f V.cover 0).lift x V.lift (h.trans V.over.symm)
  over := IsPullback.lift_fst _ _ _ _

/-- The canonical representative over the base map. -/
def projection (h : x ≫ f = y) (V : SpecialHypercover y) : (pull h V).MapOver V f :=
  ⟨Hypercover.pullMap f V.cover, IsPullback.lift_snd _ _ _ _⟩

/-- A special refinement is in particular a pointed representative over the identity. -/
def ofHom (i : W ⟶ U) : W.MapOver U (𝟙 X) := ⟨i.map.down, i.w⟩

/-- Composition of pointed maps. -/
def comp (b : V.MapOver R g) : U.MapOver R (f ≫ g) :=
  ⟨a.map.comp b.map, by
    change U.lift ≫ a.map.app 0 trivial ≫ b.map.app 0 trivial = R.lift
    rw [← Category.assoc, a.w, b.w]⟩

/-- Change only the base equality. -/
def changeBase {f' : X ⟶ Y} (h : f = f') : U.MapOver V f' :=
  ⟨a.map.changeBase h, a.w⟩

/-- Refinement of the source of a representative. -/
def refine (i : W ⟶ U) : W.MapOver V f :=
  ((ofHom i).comp a).changeBase (Category.id_comp _)

variable (t : T)

/-- The actual pointed simplicial map on components. -/
def pointed : U.stage t ⟶ V.stage t :=
  stageMapOver t a.map a.w

theorem pointed_comp (b : V.MapOver R g) :
    (a.comp b).pointed t = a.pointed t ≫ b.pointed t :=
  Under.UnderMorphism.ext (components.map_comp a.map.simplicial b.map.simplicial)

/-- The associated class of maps to the given target stage. -/
def asStage : (SpecialHR.proType x t).To (pointedHomotopyType.obj (V.stage t)) :=
  (SpecialHR.proType x t).stage ((SpecialHR.quotient x).obj U)
    (pointedHomotopyType.map (a.pointed t))

/-- Refinement by a special map leaves the represented class unchanged. -/
theorem asStage_refine (i : W ⟶ U) : (a.refine i).asStage t = a.asStage t := by
  have e : pointedHomotopyType.map ((a.refine i).pointed t) =
      (SpecialHR.diagram x t).map ((SpecialHR.quotient x).map i) ≫
        pointedHomotopyType.map (a.pointed t) :=
    (congrArg pointedHomotopyType.map ((ofHom i).pointed_comp t a)).trans
      (pointedHomotopyType.map_comp _ _)
  exact (congrArg (fun k : pointedHomotopyType.obj (W.stage t) ⟶
      pointedHomotopyType.obj (V.stage t) =>
        (SpecialHR.proType x t).stage ((SpecialHR.quotient x).obj W) k) e).trans
    ((SpecialHR.proType x t).stage_refine ((SpecialHR.quotient x).map i)
      (pointedHomotopyType.map (a.pointed t)))

end MapOver

end EtaleHomotopy.SpecialHypercover

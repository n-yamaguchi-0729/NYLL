/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Initial
public import Nyll.EtaleHomotopy.Pro.Completion.PointedHomotopy
public import Nyll.EtaleHomotopy.Components.Homotopy

/-!
# Pointed homotopy type indexed by special maps

Friedlander, *Fibrations in étale homotopy theory*, Definition 2.1.
Connected components give a diagram of pointed simplicial sets. A
homotopy relative to the lift fixes the marked simplicial vertex, hence
the diagram of pointed homotopy types factors through the quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {y : T ⟶ Y} {f : X ⟶ Y}

namespace SpecialHypercover

variable (t : T)

/-- Connected components of an ordinary hypercover with the distinguished vertex. -/
def stage (U : SpecialHypercover x) : PointedSSet.{u} :=
  Under.mk (SSet.const (Y := components.obj U.cover.simplicial) (ConnectedComponents.mk (U.lift t)))

/-- A map of hypercovers over an arbitrary scheme morphism induces a pointed
map when it preserves the lift. -/
def stageMapOver {U : SpecialHypercover x} {V : SpecialHypercover y}
    (a : U.cover.Hom V.cover f) (ha : U.lift ≫ a.app 0 trivial = V.lift) :
    U.stage t ⟶ V.stage t :=
  Under.homMk (components.map a.simplicial)
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      (congrArg (fun p : T ⟶ V.cover.obj 0 trivial => ConnectedComponents.mk (p t)) ha)))

/-- The functor of pointed simplicial sets before passage to homotopy classes. -/
def stages (x : T ⟶ X) : SpecialHypercover x ⥤ PointedSSet.{u} where
  obj U := U.stage t
  map a := stageMapOver t a.map.down a.w
  map_id U := Under.UnderMorphism.ext (components.map_id U.cover.simplicial)
  map_comp a b :=
    Under.UnderMorphism.ext (components.map_comp a.map.down.simplicial b.map.down.simplicial)

/-- The homotopy of connected components is constant on the marked vertex. -/
theorem Homotopy.components_marked {U V : SpecialHypercover x} {a b : U ⟶ V}
    (H : Homotopy a b) :
    (U.stage t).hom ▷ Δ[1] ≫ H.hom.components.h =
      SemiCartesianMonoidalCategory.fst Δ[0] Δ[1] ≫ (V.stage t).hom := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact congrArg (fun r : T ⟶ V.cover.simplicial.obj n => ConnectedComponents.mk (r t))
    (H.marked n.unop.len (SSet.stdSimplex.objEquiv z.2))

end SpecialHypercover

namespace SpecialHR

variable (x) (t : T)

/-- The pointed diagram on the ordinary homotopy category with special morphisms. -/
def diagram : SpecialHR x ⥤ HoPointedSSet.{u} :=
  CategoryTheory.Quotient.lift _ (SpecialHypercover.stages t x ⋙ pointedHomotopyType)
    (fun _ _ _ _ h => pointedHomotopyType_map_eq_of_homotopy h.some.hom.components
      (h.some.components_marked t))

/-- The pointed étale homotopy type of a scheme in the presentation of Definition 2.1. -/
def proType : Pro.{u + 1, u + 1} HoPointedSSet.{u} :=
  Pro.of (diagram x t)

end SpecialHR

end EtaleHomotopy

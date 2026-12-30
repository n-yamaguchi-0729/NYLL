/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Cofiltered
public import Nyll.EtaleHomotopy.Components.Homotopy
public import Nyll.EtaleHomotopy.Pro.Homotopy.Pro
public import Nyll.EtaleHomotopy.Pro.Homotopy.Equality

/-!
# The diagram of homotopy types on simplicial hypercovers

Take diagonals, then levelwise connected components, and pass to homotopy
types. Vertical homotopies give simplicial homotopies of the diagonals, so
the diagram descends to the homotopy category of hypercovers.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

/-- The diagonal simplicial scheme, functorially in maps over the identity. -/
def diagonals (X : SimplicialObject Scheme.{u}) :
    SimplicialHypercover X ⥤ SimplicialObject Scheme.{u} where
  obj U := U.diagonal
  map i := i.down.diagonal
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The homotopy types of connected components of the diagonals. -/
def homotopyTypes (X : SimplicialObject Scheme.{u}) : SimplicialHypercover X ⥤ HoSSet.{u} :=
  diagonals X ⋙ components ⋙ simplicialHomotopyType

theorem homotopyTypes_map_eq {X : SimplicialObject Scheme.{u}}
    {U V : SimplicialHypercover X} {f g : U ⟶ V} (h : homotopyRel X f g) :
    (homotopyTypes X).map f = (homotopyTypes X).map g :=
  h.elim fun H => simplicialHomotopyType_map_eq_of_homotopy H.components

end SimplicialHypercover

namespace SimplicialHR

/-- The homotopy type of the diagonal, on homotopy classes of hypercover maps. -/
def diagram (X : SimplicialObject Scheme.{u}) : SimplicialHR X ⥤ HoSSet.{u} :=
  CategoryTheory.Quotient.lift (SimplicialHypercover.homotopyRel X)
    (SimplicialHypercover.homotopyTypes X)
    (fun _ _ _ _ => SimplicialHypercover.homotopyTypes_map_eq)

theorem diagram_obj {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X) :
    (diagram X).obj (obj U) = simplicialHomotopyType.obj (components.obj U.diagonal) := rfl

theorem diagram_map {X : SimplicialObject Scheme.{u}} {U V : SimplicialHypercover X}
    (f : U.Hom V (𝟙 X)) :
    (diagram X).map (map f) = simplicialHomotopyType.map (components.map f.diagonal) := rfl

/-- The pro-homotopy type indexed by all simplicial hypercovers of the base. -/
def proType (X : SimplicialObject Scheme.{u}) : ProHoSSet.{u} := Pro.of (diagram X)

end SimplicialHR

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Cofiltered
public import Nyll.EtaleHomotopy.Hypercover.QuotientInitial
public import Nyll.EtaleHomotopy.Hypercover.RowAdjunction

/-!
# Restriction of hypercovers is initial

Friedlander, *Étale homotopy of simplicial schemes*, Proposition 3.4.
For every row the restriction from the homotopy category of simplicial
hypercovers to that of hypercovers of the row is initial (left final).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHR

variable (X : SimplicialObject Scheme.{u}) (s : SimplexCategoryᵒᵖ)

/-- Homotopic maps restrict to the same homotopy class in the chosen row. -/
theorem evaluate_map_eq (U V : SimplicialHypercover X) (φ ψ : U ⟶ V)
    (h : SimplicialHypercover.homotopyRel X φ ψ) :
    (SimplicialHypercover.evaluate X s ⋙ HR.quotient (X.obj s)).map φ =
      (SimplicialHypercover.evaluate X s ⋙ HR.quotient (X.obj s)).map ψ :=
  h.elim fun H => HR.map_eq_of_homotopy (U := U.row s) (V := V.row s) (H.app s)

/-- Restriction to one row on homotopy classes. -/
def evaluate : SimplicialHR X ⥤ HR (X.obj s) :=
  CategoryTheory.Quotient.lift (SimplicialHypercover.homotopyRel X)
    (SimplicialHypercover.evaluate X s ⋙ HR.quotient (X.obj s)) (evaluate_map_eq X s)

theorem evaluate_obj (U : SimplicialHypercover X) :
    (evaluate X s).obj (obj U) = HR.obj (U.row s) := rfl

theorem evaluate_map {U V : SimplicialHypercover X} (φ : U.Hom V (𝟙 X)) :
    (evaluate X s).map (map φ) = HR.map (U := U.row s) (V := V.row s) (φ.app s) := rfl

/-- Every row restriction is initial. -/
instance : (evaluate X s).Initial :=
  quotient_initial_of_adjunction (SimplicialHypercover.evaluationAdjunction X s)
    (SimplicialHypercover.homotopyRel X) (Hypercover.homotopyRel (X.obj s)) (evaluate_map_eq X s)

end SimplicialHR

end EtaleHomotopy

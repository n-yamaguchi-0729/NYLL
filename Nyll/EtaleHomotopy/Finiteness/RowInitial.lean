/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Cofiltered
public import Nyll.EtaleHomotopy.Finiteness.Ordinary
public import Nyll.EtaleHomotopy.Hypercover.RowRestriction

/-!
# Initiality of row evaluation for noetherian hypercovers

Coextension from one row preserves noetherianity. Every homotopy
class of maps from a row to a noetherian hypercover is represented
by the evaluation of a map to that coextension, followed by the
counit. Cofilteredness now gives initiality.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialNHR

variable {X : SimplicialObject Scheme.{u}} (hb : NoetherianLevels X)
  (s : SimplexCategoryᵒᵖ)

/-- Restrict to a row, retaining noetherianity. -/
def evaluate (X : SimplicialObject Scheme.{u}) (s : SimplexCategoryᵒᵖ) :
    SimplicialNHR X ⥤ NHR (X.obj s) :=
  (noetherianOrdinaryHypercover (X.obj s)).lift
    ((noetherianHypercover X).ι ⋙ SimplicialHR.evaluate X s)
    (fun U => SimplicialHypercover.Noetherian.row U.property s)

/-- The coextension of a noetherian hypercover of the selected row. -/
def coextend (V : NHR (X.obj s)) : SimplicialNHR X :=
  ⟨SimplicialHR.obj (SimplicialHypercover.coextend X s V.obj.as),
    SimplicialHypercover.Noetherian.coextend hb s V.property⟩

/-- Projection indexed by the identity of the selected row. -/
def counit (V : NHR (X.obj s)) : (evaluate X s).obj (coextend hb s V) ⟶ V :=
  ObjectProperty.homMk (HR.map (U := (SimplicialHypercover.coextend X s V.obj.as).row s)
    (V := V.obj.as) (SimplicialHypercover.Coextension.counit X s V.obj.as))

theorem exists_lift (U : SimplicialNHR X) (V : NHR (X.obj s))
    (a : (evaluate X s).obj U ⟶ V) :
    ∃ f : U ⟶ coextend hb s V, (evaluate X s).map f ≫ counit hb s V = a := by
  obtain ⟨φ, hφ⟩ := HR.map_surjective (U.obj.as.row s) V.obj.as a.hom
  let ψ := SimplicialHypercover.Coextension.lift X s V.obj.as U.obj.as φ
  refine ⟨ObjectProperty.homMk (SimplicialHR.map ψ), ?_⟩
  apply (noetherianOrdinaryHypercover (X.obj s)).ι.map_injective
  let π := SimplicialHypercover.Coextension.counit X s V.obj.as
  change HR.map (U := U.obj.as.row s)
    (V := (SimplicialHypercover.coextend X s V.obj.as).row s) (ψ.app s) ≫
      HR.map (V := V.obj.as) π = a.hom
  rw [← HR.map_comp]
  refine Eq.trans (congrArg (HR.map (U := U.obj.as.row s) (V := V.obj.as)) ?_) hφ
  exact EtaleDiagram.Hom.ext (funext fun n => funext fun _ =>
    SimplicialHypercover.Coextension.lift_counit X s V.obj.as U.obj.as φ n)

include hb

/-- Restricting noetherian hypercovers to a fixed row is initial. -/
theorem initial_evaluate : (evaluate X s).Initial := by
  have := isCofiltered hb
  refine Functor.initial_of_exists_of_isCofiltered _
    (fun V => ⟨coextend hb s V, ⟨counit hb s V⟩⟩) ?_
  intro V U a b
  obtain ⟨f, rfl⟩ := exists_lift hb s U V a
  obtain ⟨g, rfl⟩ := exists_lift hb s U V b
  obtain ⟨W, p, h⟩ := IsCofilteredOrEmpty.cone_maps f g
  refine ⟨W, p, ?_⟩
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h]

/-- Initiality still holds with all hypercovers of the fixed row as target. -/
theorem initial_evaluateHR :
    ((noetherianHypercover X).ι ⋙ SimplicialHR.evaluate X s).Initial := by
  have := hb s
  have := initial_evaluate hb s
  exact inferInstanceAs
    (evaluate X s ⋙ (noetherianOrdinaryHypercover (X.obj s)).ι).Initial

end EtaleHomotopy.SimplicialNHR

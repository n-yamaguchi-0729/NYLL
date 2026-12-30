/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Noetherian
public import Nyll.EtaleHomotopy.Fibration.PointedHomotopy

/-!
# Full subcategories of noetherian hypercovers

Use full subcategories of the homotopy categories, with no
restrictions on morphisms beyond the usual basepoint condition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A hypercover of a scheme which is noetherian in every degree. -/
def Hypercover.Noetherian {S : Scheme.{u}} (V : Hypercover S) : Prop :=
  ∀ n, AlgebraicGeometry.IsNoetherian (V.obj n trivial)

/-- Noetherianity of each row. -/
theorem SimplicialHypercover.Noetherian.row {X : SimplicialObject Scheme.{u}}
    {U : SimplicialHypercover X} (h : U.Noetherian) (s : SimplexCategoryᵒᵖ) :
    (U.row s).Noetherian := h s

/-- Noetherian hypercovers of an ordinary scheme. -/
def noetherianOrdinaryHypercover (S : Scheme.{u}) : ObjectProperty (HR S) :=
  fun V => V.as.Noetherian

/-- The full subcategory of noetherian hypercovers in the homotopy category. -/
def noetherianHypercover (X : SimplicialObject Scheme.{u}) : ObjectProperty (SimplicialHR X) :=
  fun U => U.as.Noetherian

/-- The full subcategory of pointed noetherian hypercovers. -/
def noetherianPointedHypercover {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
    (x : T ⟶ X _⦋0⦌) : ObjectProperty (PointedHR x) :=
  fun U => U.as.cover.Noetherian

/-- The noetherian homotopy category of hypercovers of a scheme. -/
abbrev NHR (S : Scheme.{u}) := (noetherianOrdinaryHypercover S).FullSubcategory

/-- The noetherian homotopy category of hypercovers of a simplicial scheme. -/
abbrev SimplicialNHR (X : SimplicialObject Scheme.{u}) :=
  (noetherianHypercover X).FullSubcategory

/-- The noetherian pointed homotopy category of hypercovers. -/
abbrev PointedNHR {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} (x : T ⟶ X _⦋0⦌) :=
  (noetherianPointedHypercover x).FullSubcategory

end EtaleHomotopy

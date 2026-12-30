/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyModelMap
public import Nyll.EtaleHomotopy.Pro.Slices.Cohomology

/-!
# Cohomology on a slice of the connected pointed homotopy category

On each space over a given base we choose a concrete marked system.
Preconnectedness makes the action on the corresponding groups strictly
functorial. The choice of models is immaterial by the formula for
their images in the total set of marked classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy

open LocalSystem.Homotopy

/-- The full subcategory of pointed homotopy types represented by connected spaces. -/
abbrev ConnectedHoPointedSSet := (show ObjectProperty HoPointedSSet.{u} from
  Preconnected).FullSubcategory

/-- Inclusion of the connected pointed homotopy category. -/
abbrev connectedInclusion : ConnectedHoPointedSSet.{u} ⥤ HoPointedSSet.{u} :=
  (show ObjectProperty HoPointedSSet.{u} from Preconnected).ι

/-- The connected pointed homotopy type of a concrete pointed space. -/
def connectedPointedType (X : PointedSSet.{u}) [X.right.IsPreconnected] :
    ConnectedHoPointedSSet.{u} :=
  ⟨pointedHomotopyType.obj X, X, inferInstance, rfl⟩

namespace LocalSystem.Homotopy

variable {M : AddCommGrpCat.{u}} {q : ℕ} {S : ConnectedHoPointedSSet.{u}}
  (a : Model M q S.obj)

/-- The marked system on a space over the base. -/
def overModel (R : Over S) : Model M q R.left.obj :=
  a.pullback R.hom.hom R.left.property

theorem overModel_zero (R : Over S) :
    (overModel a R).includeValue 0 = action R.hom.hom (a.includeValue 0) :=
  a.pullback_zero _ _

theorem overModel_triangle {R V : Over S} (l : R ⟶ V) :
    action l.left.hom ((overModel a V).includeValue 0) = (overModel a R).includeValue 0 := by
  have he : l.left.hom ≫ V.hom.hom = R.hom.hom := congrArg (connectedInclusion.map) (Over.w l)
  rw [overModel_zero, overModel_zero, ← action_comp, he]

/-- Cohomology with the pullback of a fixed local system, on the localized slice. -/
def overCohomology : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj R := (overModel a R.unop).group
  map l := Model.map (overModel_triangle a l.unop)
  map_id R := Model.map_id (overModel_triangle a (𝟙 R.unop))
  map_comp l k := Model.map_comp (overModel_triangle a k.unop) (overModel_triangle a l.unop)
    (overModel_triangle a (k.unop ≫ l.unop))

/-- The action on cohomology is computed by pullback in the total set of marked classes. -/
theorem overCohomology_map {R V : Over S} (l : R ⟶ V)
    (x : (overCohomology a).obj (op V)) :
    action l.left.hom ((overModel a V).includeValue x) =
      (overModel a R).includeValue ((overCohomology a).map l.op x) :=
  Model.map_spec (overModel_triangle a l) x

end LocalSystem.Homotopy

end EtaleHomotopy

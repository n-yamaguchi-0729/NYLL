/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedLocalDiagram
public import Nyll.EtaleHomotopy.Fibration.PointedType
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Criterion
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.ModelChange

/-!
# The diagram of pointed hypercovers in connected homotopy types

Refinements act on a particular local system through their homotopy
classes. We compare the chosen representative at each stage with the
canonical marked model of the class on the slice.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open LocalSystem LocalSystem.Homotopy PointedHypercover

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  [LocallyNoetherianLevels X] [(components.obj X).IsPreconnected]
  (x : P.spec i ⟶ X _⦋0⦌) (t : P.spec i)

/-- The connected pointed homotopy types presented by hypercover stages. -/
def connectedDiagram : PointedHR x ⥤ ConnectedHoPointedSSet.{u} :=
  ObjectProperty.lift (show ObjectProperty HoPointedSSet.{u} from Preconnected)
    (diagram x t) fun U ↦ ⟨U.as.stage t, U.as.preconnected, rfl⟩

/-- The pointed type as an object of the connected pro-category. -/
def connectedProType : Pro.{u + 1, u + 1} ConnectedHoPointedSSet.{u} :=
  Pro.of (connectedDiagram x t)

theorem connectedProType_forget :
    (Pro.map connectedInclusion).obj (connectedProType x t) = proType x t := rfl

variable {x t} {U : PointedHypercover x} {M : AddCommGrpCat.{u}} {q : ℕ}
  (a : BasedClass M q (U.stage t))

/-- A marked group on the given stage. -/
abbrev stageModel : Model M q (pointedHomotopyType.obj (U.stage t)) :=
  Model.mk (U.stage t) U.preconnected rfl a

/-- The model on the source of a representative of a refinement. -/
abbrev refinedModel (R : slice U) :
    Model M q (pointedHomotopyType.obj (R.left.as.stage t)) :=
  stageModel (U := R.left.as) (t := t) (a.pull (stageMap t (chosenRefinement R)))

/-- The object of the localized slice at a given refinement. -/
abbrev overObject (t : P.spec i) (R : slice U) :
    Over ((connectedDiagram x t).obj ((quotient x).obj U)) :=
  (Pro.Slice.overStage (connectedProType x t) (i := (quotient x).obj U) (𝟙 _)).diagram.obj R

/-- The chosen representative of the structure map agrees with the localized map. -/
theorem overObject_hom (t : P.spec i) (R : slice U) :
    (overObject t R).hom.hom =
      pointedHomotopyType.map (stageMap t (chosenRefinement R)) := by
  change (diagram x t).map R.hom ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact congrArg (diagram x t).map (exists_map R.hom).choose_spec.symm

/-- Both concrete models give the same zero class. -/
theorem refinedModel_zero (R : slice U) :
    (refinedModel a R).includeValue 0 =
      (overModel (S := (connectedDiagram x t).obj ((quotient x).obj U))
        (stageModel a) (overObject (t := t) R)).includeValue 0 := by
  erw [overModel_zero, overObject_hom t R]
  exact (Model.zero_pull (stageMap t (chosenRefinement R))
    R.left.as.preconnected U.preconnected a).symm

/-- Change of presentation of the local cohomology group on one refinement. -/
def refinedModelIso (R : slice U) : (refinedModel a R).group ≅
    (overModel (S := (connectedDiagram x t).obj ((quotient x).obj U))
        (stageModel a) (overObject (t := t) R)).group :=
  Model.changeIso (refinedModel_zero a R)

end EtaleHomotopy.PointedHR

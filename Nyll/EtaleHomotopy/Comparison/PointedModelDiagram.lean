/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedModelMap

/-!
# Local cohomology on pointed hypercovers and localized coefficients

For a fixed stage, map both the diagram obtained by descent and the one
obtained by localization to all marked classes. The two maps are
injective with the same image and commute with every refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open Comparison LocalSystem LocalSystem.Homotopy PointedHypercover

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  [LocallyNoetherianLevels X] [(components.obj X).IsPreconnected]
  {x : P.spec i ⟶ X _⦋0⦌} {U : PointedHypercover x} {M : Ab.{u}} {q : ℕ}
  (a : BasedClass M q (U.stage (P.pt i)))

/-- The cohomology diagram on the localized slice. -/
abbrev markedDiagram : (slice U)ᵒᵖ ⥤ Ab.{u + 1} :=
  ProHoPointedSSet.localDiagram (connectedProType x (P.pt i)) ((quotient x).obj U) (stageModel a)

/-- The marked class of an element of the geometric diagram. -/
def geometricClass (R : slice U) (v : localGroup a.system q R) :
    Classes M q ((diagram x (P.pt i)).obj R.left) :=
  (refinedModel a R).includeValue v.down

/-- The corresponding class for the diagram defined by localized pullback. -/
def localizedClass (R : slice U) (v : (markedDiagram a).obj (op R)) :
    Classes M q ((diagram x (P.pt i)).obj R.left) :=
  (overModel (S := (connectedDiagram x (P.pt i)).obj ((quotient x).obj U))
    (stageModel a) (overObject (P.pt i) R)).includeValue v.down

theorem localizedClass_injective (R : slice U) : Function.Injective (localizedClass a R) := by
  intro u v h
  exact ULift.ext (Model.includeValue_injective _ h)

theorem localizedClass_change (R : slice U) (v : localGroup a.system q R) :
    localizedClass a R (liftAb.map (refinedModelIso a R).hom v) = geometricClass a R v :=
  Model.changeIso_spec (refinedModel_zero a R) v.down

variable {R S : slice U} (l : R ⟶ S)

theorem localizedClass_map (v : (markedDiagram a).obj (op S)) :
    action ((diagram x (P.pt i)).map l.left) (localizedClass a S v) =
      localizedClass a R ((markedDiagram a).map l.op v) := by
  let T := (connectedDiagram x (P.pt i)).obj ((quotient x).obj U)
  let F := (Pro.Slice.overStage (connectedProType x (P.pt i))
    (i := (quotient x).obj U) (𝟙 _)).diagram
  exact overCohomology_map (S := T) (stageModel a) (F.map l) v.down

variable (D : AbelianSystemModel U.cover a.system)

/-- Naturality for the chosen representative of a morphism and the canonical
change to the representative of the composite. -/
theorem geometricClass_map (v : localGroup a.system q S) :
    action ((diagram x (P.pt i)).map l.left) (geometricClass a S v) =
      geometricClass a R ((localDiagram (U := U) D q).map l.op v) := by
  obtain ⟨g, hg⟩ := exists_map l.left
  let r := g ≫ chosenRefinement S
  let e := D.refinementIso r.val (chosenRefinement R).val
  have he := D.refinementIso_marked r (chosenRefinement R)
  have hv := localDiagram_map (U := U) D q l g hg e he
  have hc : (diagram x (P.pt i)).map l.left = pointedHomotopyType.map (stageMap (P.pt i) g) :=
    congrArg (diagram x (P.pt i)).map hg.symm
  unfold geometricClass refinedModel stageModel
  erw [Model.includeValue_mk, Model.includeValue_mk, hc, action_comparison, pull_map]
  apply congrArg (comparison M q (R.left.as.stage (P.pt i))).hom
  refine (valueClass_refine a (chosenRefinement S) g v).trans ?_
  erw [hv, ConcreteCategory.comp_apply]
  exact valueClass_change a r (chosenRefinement R) e he _

end EtaleHomotopy.PointedHR

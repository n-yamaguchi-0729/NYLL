/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Labels
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeCocycle

/-!
# Labels and edge cocycles on connected components

Locally constant labels are determined by their values on connected
components. Over a locally noetherian scheme every function of the
component is a locally constant label.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Labels

variable {S T : Scheme.{u}} {B : Type u}

/-- The function induced on the connected components. -/
def onComponents (a : Labels S B) : ConnectedComponents S → B := by
  letI : TopologicalSpace B := ⊥
  letI : DiscreteTopology B := ⟨rfl⟩
  exact a.isLocallyConstant.continuous.connectedComponentsLift

@[simp]
theorem onComponents_mk (a : Labels S B) (s : S) :
    onComponents a (ConnectedComponents.mk s) = a s := rfl

theorem onComponents_injective : Function.Injective (onComponents (S := S) (B := B)) := by
  intro a b h
  exact LocallyConstant.ext fun x => congrFun h (ConnectedComponents.mk x)

/-- Each function on the components defines a locally constant label. -/
def ofComponents [IsLocallyNoetherian S] (a : ConnectedComponents S → B) : Labels S B where
  toFun x := a (ConnectedComponents.mk x)
  isLocallyConstant := by
    have := locallyConnectedSpace_of_isLocallyNoetherian S
    have : DiscreteTopology (ConnectedComponents S) :=
      ConnectedComponents.discreteTopology_iff.mpr fun _ => isOpen_connectedComponent
    intro V
    exact (isOpen_discrete (a ⁻¹' V)).preimage ConnectedComponents.continuous_coe

@[simp]
theorem ofComponents_apply [IsLocallyNoetherian S] (a : ConnectedComponents S → B) (s : S) :
    ofComponents a s = a (ConnectedComponents.mk s) := rfl

@[simp]
theorem ofComponents_onComponents [IsLocallyNoetherian S] (a : Labels S B) :
    ofComponents (onComponents a) = a := rfl

@[simp]
theorem onComponents_ofComponents [IsLocallyNoetherian S] (a : ConnectedComponents S → B) :
    onComponents (ofComponents a) = a := by
  funext x
  obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe x
  rfl

end Labels

namespace EdgeCocycle

open Labels

variable {G : Type u} [Group G] {X Y : SimplicialObject Scheme.{u}}

/-- The labels of a component cocycle on the scheme of edges. -/
def labels [IsLocallyNoetherian (X _⦋1⦌)] (c : EdgeCocycle G (components.obj X)) :
    Labels (X _⦋1⦌) G := ofComponents c.c

@[simp]
theorem labels_apply [IsLocallyNoetherian (X _⦋1⦌)] (c : EdgeCocycle G (components.obj X))
    (x : X _⦋1⦌) : c.labels x = c.c (ConnectedComponents.mk x) := rfl

theorem labels_cocycle [IsLocallyNoetherian (X _⦋1⦌)] (c : EdgeCocycle G (components.obj X)) :
    pull (X.δ (1 : Fin 3)) c.labels = pull (X.δ 0) c.labels * pull (X.δ 2) c.labels :=
  LocallyConstant.ext fun t => c.cocycle (ConnectedComponents.mk t)

theorem labels_pullback [IsLocallyNoetherian (X _⦋1⦌)] [IsLocallyNoetherian (Y _⦋1⦌)]
    (c : EdgeCocycle G (components.obj X)) (f : Y ⟶ X) :
    (c.pullback (components.map f)).labels = pull (f.app (op ⦋1⦌)) c.labels := rfl

/-- An identity of labels on triangles suffices to produce an edge cocycle. -/
def ofLabels (a : Labels (X _⦋1⦌) G)
    (h : pull (X.δ (1 : Fin 3)) a = pull (X.δ 0) a * pull (X.δ 2) a) :
    EdgeCocycle G (components.obj X) where
  c := onComponents a
  cocycle t := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe t
    exact congrArg (fun z : Labels (X _⦋2⦌) G => z x) h

end EdgeCocycle

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Basic
public import Nyll.EtaleHomotopy.Rigid.Component
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Descent on connected components

Along an open surjection from a locally noetherian scheme, a function on connected
components descends as soon as it identifies points of each fiber. For simplicial
schemes this gives a criterion for a map to induce a bijection on connected components
using only vertices and edges.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A function on components descends through an open surjection when it identifies
points over the same point of the base. -/
theorem exists_component_descent {X Y : Scheme.{u}} (p : X ⟶ Y)
    [IsLocallyNoetherian X] [Surjective p] (hp : IsOpenMap p)
    {S : Type*} (f : ConnectedComponents X → S)
    (h : ∀ x y : X, p x = p y → f (.mk x) = f (.mk y)) :
    ∃ g : ConnectedComponents Y → S, ∀ x : X, g (.mk (p x)) = f (.mk x) := by
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have := locallyConnectedSpace_of_isLocallyNoetherian X
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.mpr fun _ => isOpen_connectedComponent
  let q : C(X, Y) := ⟨p, p.continuous⟩
  have hq : Topology.IsQuotientMap q := hp.isQuotientMap p.continuous p.surjective
  let F : C(X, S) := ⟨f ∘ ConnectedComponents.mk,
    (continuous_of_discreteTopology (f := f)).comp ConnectedComponents.continuous_coe⟩
  have hF : Function.FactorsThrough F q := h
  refine ⟨(hq.lift F hF).continuous.connectedComponentsLift, fun x => ?_⟩
  exact congrArg (fun k : C(X, S) => k x) (hq.lift_comp F hF)

variable {U X : SimplicialObject Scheme.{u}}

/-- The component of a vertex of a simplicial scheme. -/
def componentOfVertex (X : SimplicialObject Scheme.{u}) (x : X _⦋0⦌) :
    (components.obj X).π₀ := SSet.π₀.mk (ConnectedComponents.mk x)

/-- Every component is represented by a vertex. -/
theorem componentOfVertex_surjective (X : SimplicialObject Scheme.{u}) :
    Function.Surjective (componentOfVertex X) := by
  intro c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe (α := X _⦋0⦌) x
  exact ⟨x, rfl⟩

/-- An edge identifies the components of its endpoints. -/
theorem componentOfVertex_edge (X : SimplicialObject Scheme.{u}) (z : X _⦋1⦌) :
    componentOfVertex X (X.δ (1 : Fin 2) z) = componentOfVertex X (X.δ (0 : Fin 2) z) :=
  SSet.π₀.sound (SSet.Edge.mk' (X := components.obj X) (ConnectedComponents.mk z))

/-- Functoriality of the component of a vertex. -/
@[simp]
theorem map_componentOfVertex (f : U ⟶ X) (x : U _⦋0⦌) :
    SSet.mapπ₀ (components.map f) (componentOfVertex U x) =
      componentOfVertex X (f.app (op ⦋0⦌) x) := rfl

/-- To prove bijectivity on components it suffices to lift vertices, edges, and pairs
of vertices over a single point. The vertex projection must be an open surjection
and the source must be locally noetherian in degree zero. -/
theorem bijective_mapπ₀_of_lift_edges (f : U ⟶ X) [IsLocallyNoetherian (U _⦋0⦌)]
    [Surjective (f.app (op ⦋0⦌))] [Surjective (f.app (op ⦋1⦌))]
    (hf : IsOpenMap (f.app (op ⦋0⦌)))
    (he : ∀ x y : U _⦋0⦌, f.app (op ⦋0⦌) x = f.app (op ⦋0⦌) y →
      componentOfVertex U x = componentOfVertex U y) :
    Function.Bijective (SSet.mapπ₀ (components.map f)) := by
  obtain ⟨g, hg⟩ := exists_component_descent (f.app (op ⦋0⦌)) hf
    (SSet.π₀.mk (X := components.obj U)) he
  have heq : ∀ ⦃x y⦄ (_ : (components.obj X).Edge x y), g x = g y := by
    intro x y e
    obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (α := X _⦋1⦌) e.edge
    obtain ⟨w, rfl⟩ := (f.app (op ⦋1⦌)).surjective z
    refine (congrArg g e.src_eq.symm).trans (Eq.trans ?_ (congrArg g e.tgt_eq))
    rw [← hz]
    change g (.mk (X.δ (1 : Fin 2) (f.app (op ⦋1⦌) w))) =
      g (.mk (X.δ (0 : Fin 2) (f.app (op ⦋1⦌) w)))
    have hδ (i : Fin 2) : f.app (op ⦋1⦌) ≫ X.δ i = U.δ i ≫ f.app (op ⦋0⦌) :=
      (f.naturality (SimplexCategory.δ i).op).symm
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hδ, hδ,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hg, hg]
    exact componentOfVertex_edge U w
  let G := SSet.π₀.lift (X := components.obj X) g heq
  have hG : Function.LeftInverse G (SSet.mapπ₀ (components.map f)) := by
    intro c
    obtain ⟨x, rfl⟩ := componentOfVertex_surjective U c
    exact hg x
  refine ⟨hG.injective, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := componentOfVertex_surjective X c
  obtain ⟨y, rfl⟩ := (f.app (op ⦋0⦌)).surjective x
  exact ⟨componentOfVertex U y, rfl⟩

end EtaleHomotopy

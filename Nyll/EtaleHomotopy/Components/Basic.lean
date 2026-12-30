/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Connected components of simplicial schemes

We take connected components of the underlying topological spaces levelwise.
The result is a simplicial set, as in Friedlander, *Étale homotopy of simplicial schemes*, §5.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Connected components of the underlying topological space of a scheme. -/
def schemeComponents : Scheme.{u} ⥤ Type u where
  obj X := ConnectedComponents X
  map f := TypeCat.ofHom f.continuous.connectedComponentsMap
  map_id X := by
    ext x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rfl

/-- A scheme map sends the component of a point to the component of its image. -/
@[simp]
theorem schemeComponents_map_mk {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    schemeComponents.map f (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

/-- The simplicial set of connected components of a simplicial scheme. -/
def components : SimplicialObject Scheme.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ Scheme.{u} (Type u)).obj schemeComponents

/-- Functoriality of the simplicial set of components, evaluated on a point. -/
@[simp]
theorem components_map_app_mk {X Y : SimplicialObject Scheme.{u}} (f : X ⟶ Y)
    (s : SimplexCategoryᵒᵖ) (x : X.obj s) :
    (components.map f).app s (ConnectedComponents.mk x) = ConnectedComponents.mk (f.app s x) :=
  rfl

end EtaleHomotopy

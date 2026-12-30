/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Obstruction
public import Nyll.EtaleHomotopy.Finiteness.EdgeLift

/-!
# A refinement on horizontal degrees zero and one is already impossible

The bounded refinement theorem truncates the source as well as the
target. If the source must be an entire noetherian hypercover of the
binary simplicial scheme, there are no compatible maps to the parity
cover even on the vertices and edges in vertical degree zero. Arbitrarily
high simplices in the source force arbitrarily large vertex heights.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}}

/-- The vertex and edge maps in vertical degree zero of a refinement.
We only ask for compatibility over the base on the vertices. -/
structure SimplicialHypercover.VertexEdgeMap (U V : SimplicialHypercover X) where
  /-- Map on horizontal vertices. -/
  onVertices : U.vertices _⦋0⦌ ⟶ V.vertices _⦋0⦌
  /-- Map on horizontal edges. -/
  onEdges : U.vertices _⦋1⦌ ⟶ V.vertices _⦋1⦌
  /-- The map on vertices is over the base. -/
  over : onVertices ≫ V.vertexMap.app (op ⦋0⦌) = U.vertexMap.app (op ⦋0⦌)
  /-- Both endpoints are respected. -/
  endpoint (i : Fin 2) :
    U.vertices.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ≫ onVertices =
      onEdges ≫ V.vertices.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op

/-- The restricted data of a map of hypercovers. -/
def SimplicialHypercover.Hom.vertexEdgeMap {U V : SimplicialHypercover X}
    (φ : U.Hom V (𝟙 X)) : U.VertexEdgeMap V where
  onVertices := φ.vertices.app (op ⦋0⦌)
  onEdges := φ.vertices.app (op ⦋1⦌)
  over := NatTrans.congr_app (φ.vertices_vertexMap.trans (Category.comp_id _)) _
  endpoint i := φ.vertices.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op

namespace Parity

open DiscreteCover

variable (S : Scheme.{u})

/-- The labels of horizontal simplices in the parity cover. -/
def wordLabels : components.obj (cover S).vertices ⟶ words :=
  components.map (toWords S) ≫ labels S words

theorem wordLabels_parity :
    wordLabels S ≫ parity = components.map (cover S).vertexMap ≫ labels S binary := by
  rw [wordLabels, Category.assoc, ← map_labels, ← Category.assoc, ← components.map_comp,
    toWords_map]

variable {S} {V : SimplicialHypercover (base S)} (a : V.VertexEdgeMap (cover S))

/-- The labels of horizontal vertices induced by the partial map. -/
def vertexLabels : components.obj V.vertices _⦋0⦌ ⟶ words _⦋0⦌ :=
  schemeComponents.map a.onVertices ≫ (wordLabels S).app (op ⦋0⦌)

/-- The labels of horizontal edges induced by the partial map. -/
def edgeLabels : components.obj V.vertices _⦋1⦌ ⟶ words _⦋1⦌ :=
  schemeComponents.map a.onEdges ≫ (wordLabels S).app (op ⦋1⦌)

theorem vertexLabels_parity (v : components.obj V.vertices _⦋0⦌) :
    parity.app _ (vertexLabels a v) = (components.map V.vertexMap ≫ labels S binary).app _ v := by
  have h := NatTrans.congr_app (wordLabels_parity S) (op ⦋0⦌)
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  have g := (schemeComponents.map_comp a.onVertices
    ((cover S).vertexMap.app (op ⦋0⦌))).symm.trans (congrArg schemeComponents.map a.over)
  exact (ConcreteCategory.congr_hom h (schemeComponents.map a.onVertices v)).trans
    (congrArg ((labels S binary).app (op ⦋0⦌)) (ConcreteCategory.congr_hom g v))

theorem vertexLabels_endpoint (e : components.obj V.vertices _⦋1⦌) (i : Fin 2) :
    vertexLabels a (vertexAt e i) = vertexAt (edgeLabels a e) i := by
  let k := (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
  have h := (schemeComponents.map_comp (V.vertices.map k) a.onVertices).symm.trans
    ((congrArg schemeComponents.map (a.endpoint i)).trans (schemeComponents.map_comp _ _))
  exact (congrArg ((wordLabels S).app (op ⦋0⦌)) (ConcreteCategory.congr_hom h e)).trans
    (ConcreteCategory.congr_hom ((wordLabels S).naturality k) (schemeComponents.map a.onEdges e))

include a in
/-- A full source with a compatible map on horizontal vertices and edges
must have infinitely many components in bidegree `(0,0)`. -/
theorem infinite_vertices_of_edge_map [Nonempty S] :
    ¬ Finite (ConnectedComponents (V.vertices _⦋0⦌)) :=
  not_finite_vertices_of_edges (vertexLabels a) (components.map V.vertexMap ≫ labels S binary)
    (vertexLabels_parity a) (edgeLabels a) (vertexLabels_endpoint a)
    (fun n => surjective_labels V.vertexMap n inferInstance)

/-- In particular no arbitrarily extended noetherian source can realize
a bounded refinement in horizontal degrees zero and one. -/
theorem no_vertex_edge_map [Nonempty S] (h : V.Noetherian) :
    IsEmpty (V.VertexEdgeMap (cover S)) :=
  ⟨fun f => infinite_vertices_of_edge_map f (h.vertices.finite_components (op ⦋0⦌))⟩

end Parity

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Edges
public import Nyll.EtaleHomotopy.Pro.Simplicial.Components

/-!
# Vertex transport inside one simplex

Every vertex maps to the fiber over the simplex. The edge from the
initial vertex compares these maps. This gives the compatibility
needed to recover morphisms of local systems from their monodromy.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

open SimplexCategory

variable {n : SimplexCategory} {s : X.obj (op n)} {x : X _⦋0⦌}

/-- The map selecting the edge from the initial vertex to the chosen one. -/
def initialEdge (a : ⦋0⦌ ⟶ n) : ⦋1⦌ ⟶ n :=
  mkOfLe 0 (Hom.toOrderHom a 0) (Fin.zero_le _)

/-- The selected edge starts at zero. -/
theorem initialEdge_src (a : ⦋0⦌ ⟶ n) :
    δ 1 ≫ initialEdge a = const ⦋0⦌ n 0 := by
  refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  rw [Fin.eq_zero j]
  rfl

/-- The selected edge ends at the given vertex. -/
theorem initialEdge_tgt (a : ⦋0⦌ ⟶ n) : δ 0 ≫ initialEdge a = a := by
  refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  rw [Fin.eq_zero j]
  rfl

/-- The edge from the initial vertex to a specified vertex in a simplex. -/
def fromFirst (a : ⦋0⦌ ⟶ n) (h : X.map a.op s = x) : X.Edge (vertexAt s 0) x :=
  SSet.Edge.mk (X.map (initialEdge a).op s)
    (by
      unfold vertexAt
      rw [← initialEdge_src a, op_comp, X.map_comp]
      rfl)
    (by
      refine Eq.trans ?_ h
      conv_rhs => rw [← initialEdge_tgt a, op_comp, X.map_comp]
      rfl)

/-- Transport along the selected edge agrees with the two direct
transports to the ambient simplex. -/
@[reassoc]
theorem along_fromFirst (L : LocalSystem X A) (a : ⦋0⦌ ⟶ n) (h : X.map a.op s = x) :
    (L.along (fromFirst a h)).hom ≫ L.transport a h =
      L.transport (const ⦋0⦌ n 0) (y := s) rfl := by
  let e := fromFirst a h
  have t : X.map (initialEdge a).op s = e.edge := rfl
  have ht : L.transport (δ 0) e.tgt_eq ≫ L.transport (initialEdge a) t = L.transport a h := by
    have h' := L.transport_square (δ 0) (initialEdge a) a (𝟙 n)
      (by rw [initialEdge_tgt, Category.comp_id]) e.tgt_eq t h
      (show X.map (𝟙 n).op s = s by rw [op_id, X.map_id]; rfl)
    rwa [L.transport_id, Category.comp_id] at h'
  rw [← ht, along_hom_transport_assoc]
  have h' := L.transport_square (δ 1) (initialEdge a) (const ⦋0⦌ n 0) (𝟙 n)
    (by rw [initialEdge_src, Category.comp_id]) e.src_eq t rfl
    (show X.map (𝟙 n).op s = s by rw [op_id, X.map_id]; rfl)
  rwa [L.transport_id, Category.comp_id] at h'

end EtaleHomotopy.LocalSystem

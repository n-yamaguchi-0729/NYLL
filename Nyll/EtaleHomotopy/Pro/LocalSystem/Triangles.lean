/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Vertex
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

/-!
# Paths from the initial vertex

The fundamental groupoid identifies paths around a triangle. Applied
inside a simplex this makes transport from the initial vertex compatible
with every simplicial operator.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

open SimplexCategory SSet.FundamentalGroupoid

variable {m n : SimplexCategory} {s : X.obj (op n)} {x : X.obj (op m)}
  {p q : X _⦋0⦌}

/-- Going first to one vertex and then along a selected edge gives the
direct path to its other end. -/
theorem fromFirst_step (a b : ⦋0⦌ ⟶ n) (ha : X.map a.op s = p) (hb : X.map b.op s = q)
    (e : X.Edge p q) (hle : Hom.toOrderHom a 0 ≤ Hom.toOrderHom b 0)
    (he : X.map (mkOfLe _ _ hle).op s = e.edge) :
    homMk (fromFirst a ha) ≫ homMk e = homMk (fromFirst b hb) := by
  let t : ⦋2⦌ ⟶ n := mkOfLeComp 0 _ _ (Fin.zero_le _) hle
  refine (SSet.Edge.CompStruct.mk (X.map t.op s) ?_ ?_ ?_).homMk_comp
  · have h : δ 2 ≫ t = initialEdge a := Hom.ext_one_left _ _
    change X.map (δ 2).op (X.map t.op s) = X.map (initialEdge a).op s
    rw [← h, op_comp, X.map_comp]
    rfl
  · have h : δ 0 ≫ t = mkOfLe _ _ hle := Hom.ext_one_left _ _
    rw [← h, op_comp, X.map_comp] at he
    exact he
  · have h : δ 1 ≫ t = initialEdge b := Hom.ext_one_left _ _
    change X.map (δ 1).op (X.map t.op s) = X.map (initialEdge b).op s
    rw [← h, op_comp, X.map_comp]
    rfl

/-- The edge going to the initial vertex of a restriction. -/
def firstPath (a : m ⟶ n) (h : X.map a.op s = x) :
    X.Edge (vertexAt s 0) (vertexAt x 0) :=
  fromFirst (const ⦋0⦌ m 0 ≫ a) (s := s) (by
    rw [op_comp, X.map_comp]
    exact congrArg (X.map (const ⦋0⦌ m 0).op) h)

/-- Restricting to a face and then to a vertex is the same path as
directly selecting that vertex. -/
theorem firstPath_fromFirst (a : ⦋0⦌ ⟶ m) (b : m ⟶ n)
    (ha : X.map a.op x = p) (hb : X.map b.op s = x) {c : ⦋0⦌ ⟶ n}
    (he : a ≫ b = c) (hc : X.map c.op s = p) :
    homMk (firstPath b hb) ≫ homMk (fromFirst a ha) = homMk (fromFirst c hc) := by
  subst c
  unfold firstPath
  refine fromFirst_step _ _ _ _ _ ((Hom.toOrderHom b).monotone (Fin.zero_le _)) ?_
  have h : initialEdge a ≫ b =
      mkOfLe _ _ ((Hom.toOrderHom b).monotone (Fin.zero_le (Hom.toOrderHom a 0))) :=
    Hom.ext_one_left _ _
  erw [← h, op_comp, X.map_comp]
  exact congrArg (X.map (initialEdge a).op) hb

end EtaleHomotopy.LocalSystem

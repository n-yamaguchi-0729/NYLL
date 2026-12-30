/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Vertex
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Monodromy

/-!
# Extending a morphism of monodromies to all simplices

Use the first vertex to define a map on every fiber. Compatibility of
the morphism with edge transport proves that every other vertex gives
the same map.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

open SimplexCategory

variable {L M : LocalSystem X A} (φ : L.monodromy ⟶ M.monodromy)
  {n m : SimplexCategory}

/-- Map on a fiber obtained by extension from the initial vertex. -/
noncomputable def extendVertex (x : X.obj (op n)) : L.fiber x ⟶ M.fiber x :=
  (L.transportIso (const ⦋0⦌ n 0) (y := x) rfl).inv ≫
    φ.app (.mk (vertexAt x 0)) ≫ M.transport (const ⦋0⦌ n 0) (y := x) rfl

/-- Compatibility with transport from the initial vertex. -/
theorem extendVertex_initial (x : X.obj (op n)) :
    L.transport (const ⦋0⦌ n 0) (y := x) rfl ≫ extendVertex φ x =
      φ.app (.mk (vertexAt x 0)) ≫ M.transport (const ⦋0⦌ n 0) (y := x) rfl :=
  Iso.hom_inv_id_assoc (L.transportIso (const ⦋0⦌ n 0) (y := x) rfl) _

/-- Compatibility with transport from an arbitrary vertex. -/
theorem extendVertex_transport {x : X.obj (op n)} {p : X _⦋0⦌} (a : ⦋0⦌ ⟶ n)
    (h : X.map a.op x = p) :
    L.transport a h ≫ extendVertex φ x = φ.app (.mk p) ≫ M.transport a h := by
  have hn := φ.naturality (SSet.FundamentalGroupoid.homMk (fromFirst a h))
  erw [L.monodromy_homMk, M.monodromy_homMk] at hn
  apply (cancel_epi (L.along (fromFirst a h)).hom).mp
  erw [along_fromFirst_assoc, extendVertex_initial,
    ← Category.assoc (L.along _).hom, hn, Category.assoc, along_fromFirst]
  rfl

/-- Over a vertex the extended map is the given component. -/
theorem extendVertex_vertex (p : X _⦋0⦌) :
    extendVertex φ p = φ.app (.mk p) := by
  have h : X.map (𝟙 ⦋0⦌).op p = p := by rw [op_id, X.map_id]; rfl
  have he := extendVertex_transport φ _ h
  erw [transport_id, transport_id, Category.id_comp, Category.comp_id] at he
  exact he

/-- The extension commutes with the transport of every simplicial operator. -/
theorem extendVertex_naturality {x : X.obj (op m)} {y : X.obj (op n)}
    (a : m ⟶ n) (h : X.map a.op y = x) :
    L.transport a h ≫ extendVertex φ y = extendVertex φ x ≫ M.transport a h := by
  let b := const ⦋0⦌ m 0
  have e : X.map (b ≫ a).op y = vertexAt x 0 := by
    rw [op_comp, X.map_comp]
    exact congrArg (X.map b.op) h
  have ht (N : LocalSystem X A) :
      N.transport (b ≫ a) e = N.transport b (y := x) rfl ≫ N.transport a h :=
    N.transport_comp b a rfl h e
  apply (cancel_epi (L.transportIso b (y := x) rfl).hom).mp
  have he := extendVertex_transport φ _ e
  erw [ht L, ht M, Category.assoc] at he
  refine he.trans ?_
  erw [← Category.assoc, ← extendVertex_initial, Category.assoc]
  rfl

end EtaleHomotopy.LocalSystem

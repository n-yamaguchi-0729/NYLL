/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Parity
public import Nyll.EtaleHomotopy.Pro.Simplicial.Components

/-!
# The parity obstruction already on edges

A vertex labeling by natural numbers which is nondecreasing along
edges extends to a simplicial labeling by nondecreasing words. If its
parity is prescribed by a degreewise surjection onto the binary words,
there must be infinitely many vertices. The labels on higher simplices
do not have to be supplied.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Parity

variable {V : SSet.{u}} (f : V _⦋0⦌ → words.{u} _⦋0⦌)
  (hf : ∀ e : V _⦋1⦌, height (f (vertexAt e 0)) ≤ height (f (vertexAt e 1)))

/-- Label any simplex by the heights of its vertices. -/
def wordOfVertices : V ⟶ words.{u} where
  app s := TypeCat.ofHom fun x => ULift.up
    { toFun := fun i => height (f (vertexAt x i))
      monotone' := by
        intro i j hij
        have h := hf (V.map (SimplexCategory.mkOfLe i j hij).op x)
        rw [vertexAt_map, vertexAt_map] at h
        exact h }
  naturality a b g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    apply OrderHom.ext
    funext i
    exact congrArg (fun v => height (f v)) (vertexAt_map x g.unop i)

variable (p : V ⟶ binary) (hp : ∀ v : V _⦋0⦌, parity.app _ (f v) = p.app _ v)

include hp in
/-- Only parity at the vertices is needed to determine the binary word. -/
theorem wordOfVertices_parity : wordOfVertices f hf ≫ parity = p := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  funext i
  have h : parity.app _ (f (vertexAt x i)) = vertexAt (p.app s x) i :=
    (hp (vertexAt x i)).trans
      (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.const ⦋0⦌ s.unop i).op) x)
  exact congrArg (fun v : binary _⦋0⦌ => v.down 0) h

include hp in
/-- Even a lift specified on vertices and edges alone requires infinitely
many vertices when the source covers all binary words. -/
theorem not_finite_vertices_of_edges
    (g : V _⦋1⦌ → words.{u} _⦋1⦌)
    (h : ∀ (e : V _⦋1⦌) (i : Fin 2), f (vertexAt e i) = vertexAt (g e) i)
    (hs : ∀ s, Function.Surjective (p.app s)) : ¬ Finite (V _⦋0⦌) := by
  have hm (e : V _⦋1⦌) : height (f (vertexAt e 0)) ≤ height (f (vertexAt e 1)) := by
    rw [h, h]
    exact (g e).down.monotone (Fin.zero_le (1 : Fin 2))
  apply not_finite_vertices (wordOfVertices f hm)
  rw [wordOfVertices_parity f hm p hp]
  exact hs

end EtaleHomotopy.Parity

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.TransportPaths
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Face

/-!
# Initial vertices and paths in a coskeleton

The coskeleton retains the entire two-truncation. Its inverse comparison
recovers singular vertices and edges together with their incidence relations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Coskeleton LocalSystem
open Singular (S)

variable (k : ℕ) (Z : TopCat.{u})

/-- The inverse of the coskeleton unit on the two-truncation. -/
def recoverSingular : (SSet.truncation 2).obj (layer k Z) ⟶
    (SSet.truncation 2).obj (S Z) := by
  have := unit_truncation (S Z) (show 2 ≤ k + 2 by omega)
  exact inv ((SSet.truncation 2).map (includeSingular k Z))

variable {Z} {m : ℕ}

theorem recoverSingular_unit (hm : m ≤ 2) (t : S Z _⦋m⦌) :
    (recoverSingular k Z).app (op ⟨⦋m⦌, hm⟩) ((includeSingular k Z).app _ t) = t := by
  have := unit_truncation (S Z) (show 2 ≤ k + 2 by omega)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id
    ((SSet.truncation 2).map (includeSingular k Z))) (op ⟨⦋m⦌, hm⟩)) t

variable {k}

/-- The point of the original space at the first vertex of a coskeleton simplex. -/
def vertex (x : layer k Z _⦋m⦌) : Z :=
  TopCat.toSSetObj₀Equiv ((recoverSingular k Z).app (op ⟨⦋0⦌, by decide⟩) (vertexAt x 0))

theorem vertex_unit (k : ℕ) (t : S Z _⦋m⦌) :
    vertex ((includeSingular k Z).app _ t) = Singular.vertex t := by
  let p := includeSingular k Z
  have h : vertexAt (p.app _ t) 0 = p.app _ (vertexAt t 0) :=
    ConcreteCategory.congr_hom (p.naturality (const ⦋0⦌ ⦋m⦌ 0).op).symm t
  unfold vertex
  rw [h]
  exact congrArg TopCat.toSSetObj₀Equiv (recoverSingular_unit k (by decide) (vertexAt t 0))

variable (x : layer k Z _⦋m + 1⦌)

theorem vertex_δ (j : Fin (m + 2)) (hj : j ≠ 0) :
    vertex ((layer k Z).δ j x) = vertex x := by
  have h : vertexAt ((layer k Z).δ j x) 0 = vertexAt x 0 := by
    refine (vertexAt_map x (δ j) 0).trans (congrArg (vertexAt x) ?_)
    exact Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero hj)
  unfold vertex
  rw [h]

/-- The path along the first edge of a coskeleton simplex. -/
def initialPath : Path (vertex x) (vertex ((layer k Z).δ 0 x)) :=
  singularPath (Z := Z) (SSet.Edge.ofTruncated
    ((firstPath (δ 0) (s := x) rfl).toTruncated.map (recoverSingular k Z)))

theorem initialPath_unit (k : ℕ) (t : S Z _⦋m + 1⦌) (u : I) :
    initialPath ((includeSingular k Z).app _ t) u =
      TopCat.toSSetObj₁Equiv ((S Z).map (mkOfLe (n := m + 1) 0 1 (Fin.zero_le _)).op t)
        (TopCat.I.homeomorph.symm u) := by
  let p := includeSingular k Z
  let a := mkOfLe (n := m + 1) 0 1 (Fin.zero_le _)
  have h : (layer k Z).map a.op (p.app _ t) = p.app _ ((S Z).map a.op t) :=
    ConcreteCategory.congr_hom (p.naturality a.op).symm t
  change TopCat.toSSetObj₁Equiv ((recoverSingular k Z).app (op ⟨⦋1⦌, by decide⟩)
    ((layer k Z).map a.op (p.app _ t))) _ = _
  rw [h]
  exact congrArg (fun y ↦ TopCat.toSSetObj₁Equiv y (TopCat.I.homeomorph.symm u))
    (recoverSingular_unit k (by decide) ((S Z).map a.op t))

end EtaleHomotopy.Whitehead.Obstruction

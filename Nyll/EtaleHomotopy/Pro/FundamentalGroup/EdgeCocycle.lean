/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Algebra.Group.Basic

/-!
# Pointed edge cocycles

A cocycle assigns a left translation to each edge, acting on the
trivial right torsor. Thus the two short edges of a triangle
multiply in reverse order. Pointed changes of trivialization are
the identity at the chosen vertex.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy

/-- A possibly nonabelian cocycle in degree one. -/
@[ext]
structure EdgeCocycle (G : Type v) [Group G] (X : SSet.{u}) where
  /-- Transport along a directed edge. -/
  c : X _⦋1⦌ → G
  /-- The triangle identity. -/
  cocycle : ∀ t : X _⦋2⦌, c (X.δ 1 t) = c (X.δ 0 t) * c (X.δ 2 t)

namespace EdgeCocycle

variable {G : Type v} [Group G] {X Y Z : SSet.{u}} (c d : EdgeCocycle G X)

/-- Transport along a degenerate edge is the identity. -/
@[simp]
theorem degenerate (x : X _⦋0⦌) : c.c (X.σ 0 x) = 1 := by
  have e : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have h : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 (X.δ 1 (X.σ 0 x)) :=
      X.δ_comp_σ_of_gt_apply (show (0 : Fin 1).castSucc < 1 by decide) _
    exact h.trans (congrArg (X.σ 0) (X.δ_comp_σ_succ_apply 0 x))
  have h := c.cocycle (X.σ 0 (X.σ 0 x))
  rw [X.δ_comp_σ_succ'_apply (show (1 : Fin 3) = (0 : Fin 2).succ by rfl),
    X.δ_comp_σ_self'_apply (show (0 : Fin 3) = (0 : Fin 2).castSucc by rfl), e] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- A pointed change of trivialization carrying one cocycle to another. -/
def Gauge (x : X _⦋0⦌) : Prop :=
  ∃ a : X _⦋0⦌ → G, a x = 1 ∧
    ∀ e : X _⦋1⦌, d.c e * a (X.δ 1 e) = a (X.δ 0 e) * c.c e

/-- Restrict an edge cocycle along a simplicial map. -/
def pullback (f : Y ⟶ X) : EdgeCocycle G Y where
  c e := c.c (f.app (op ⦋1⦌) e)
  cocycle t := by
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
    exact c.cocycle _

@[simp]
theorem pullback_c (f : Y ⟶ X) (e : Y _⦋1⦌) :
    (c.pullback f).c e = c.c (f.app (op ⦋1⦌) e) := rfl

@[simp]
theorem pullback_id : c.pullback (𝟙 X) = c := rfl

theorem pullback_comp (f : Y ⟶ X) (g : Z ⟶ Y) :
    c.pullback (g ≫ f) = (c.pullback f).pullback g := rfl

end EdgeCocycle

end EtaleHomotopy

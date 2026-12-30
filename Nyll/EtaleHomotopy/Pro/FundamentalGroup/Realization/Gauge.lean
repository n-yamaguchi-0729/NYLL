/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeClasses

/-!
# Changes of frame for arbitrary edge cocycles

For the comparison with singular realization it is useful to keep the
vertex labels witnessing a change of frame. In particular we can then
glue compatible labels across a pushout, even on disconnected spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X Y : SSet.{u}}
  {c d b : EdgeCocycle G X} {a p : X _⦋0⦌ → G}

/-- A function on vertices which intertwines the two systems of transport. -/
def Intertwines (c d : EdgeCocycle G X) (a : X _⦋0⦌ → G) : Prop :=
  ∀ e : X _⦋1⦌, d.c e * a (X.δ 1 e) = a (X.δ 0 e) * c.c e

/-- The constant identity function preserves a transport. -/
theorem Intertwines.refl (c : EdgeCocycle G X) : Intertwines c c 1 :=
  fun _ ↦ (mul_one _).trans (one_mul _).symm

/-- Invert a change of frame. -/
theorem Intertwines.symm (h : c.Intertwines d a) : d.Intertwines c a⁻¹ := by
  intro e
  simp only [Pi.inv_apply]
  apply mul_left_cancel (a := a (X.δ 0 e))
  rw [← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Compose changes of frame. -/
theorem Intertwines.trans (h : c.Intertwines d a) (k : d.Intertwines b p) :
    c.Intertwines b (p * a) := by
  intro e
  simp only [Pi.mul_apply]
  rw [← mul_assoc, k, mul_assoc, h, mul_assoc]

/-- Restrict a change of frame. -/
theorem Intertwines.pullback (h : c.Intertwines d a) (f : Y ⟶ X) :
    (c.pullback f).Intertwines (d.pullback f) (a ∘ f.app (op ⦋0⦌)) := by
  intro e
  simp only [Function.comp_apply, SSet.δ_naturality_apply]
  exact h _

/-- The new edge labels after changing frames at all vertices. -/
def change (c : EdgeCocycle G X) (a : X _⦋0⦌ → G) : EdgeCocycle G X where
  c e := a (X.δ 0 e) * c.c e * (a (X.δ 1 e))⁻¹
  cocycle t := by
    have h₀ : X.δ 0 (X.δ 0 t) = X.δ 0 (X.δ 1 t) := X.δ_comp_δ_self_apply (i := 0) t
    have h₁ : X.δ 0 (X.δ 2 t) = X.δ 1 (X.δ 0 t) :=
      X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 from by decide) t
    have h₂ : X.δ 1 (X.δ 1 t) = X.δ 1 (X.δ 2 t) := X.δ_comp_δ_self_apply (i := 1) t
    rw [h₀, h₁, h₂, c.cocycle]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- The change of frame really intertwines the resulting cocycles. -/
theorem intertwines_change (c : EdgeCocycle G X) (a : X _⦋0⦌ → G) :
    c.Intertwines (c.change a) a :=
  fun _ ↦ inv_mul_cancel_right _ _

/-- A fixed change of frame determines the resulting transport uniquely. -/
theorem Intertwines.eq_change (h : c.Intertwines d a) : d = c.change a := by
  refine EdgeCocycle.ext (funext fun e ↦ ?_)
  exact (eq_mul_inv_iff_mul_eq).mpr (h e)

/-- Unpointed equivalence on transport systems with values in `G`.
The second clause keeps track of all changes of frame, including automorphisms. -/
structure Comparison (G : Type v) [Group G] (f : X ⟶ Y) : Prop where
  /-- Every system comes by restriction, up to a change of frame. -/
  lift : ∀ c : EdgeCocycle G X, ∃ d : EdgeCocycle G Y, ∃ a, c.Intertwines (d.pullback f) a
  /-- Changes of frame extend uniquely. -/
  descend : ∀ c d : EdgeCocycle G Y, ∀ a, (c.pullback f).Intertwines (d.pullback f) a →
    ∃! b, c.Intertwines d b ∧ b ∘ f.app (op ⦋0⦌) = a

end EtaleHomotopy.EdgeCocycle

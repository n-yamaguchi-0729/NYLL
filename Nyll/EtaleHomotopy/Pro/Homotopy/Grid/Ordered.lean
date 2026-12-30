/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Weights

/-!
# Affine families indexed by finite nonempty linear orders

Ordering the vertices lets us use a finite ordered family as a
standard simplex, independently of the specific chosen indexing type.
A probability vector can be restricted to its support without loss
of any coordinate after mapping back along the inclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

namespace EtaleHomotopy.Grid

open Subdivision

section Support

variable {A : Type} (w : StdSimplex ℝ A)

/-- The ordered support of a weight vector. -/
abbrev Active := {a // a ∈ w.weights.support}

instance active_nonempty : Nonempty (Active w) :=
  let ⟨a, ha⟩ := w.support_weights_nonempty
  ⟨⟨a, ha⟩⟩

/-- The same probability vector indexed only by its nonzero coordinates. -/
def onActive : StdSimplex ℝ (Active w) where
  weights := Finsupp.subtypeDomain (· ∈ w.weights.support) w.weights
  nonneg a := w.nonneg a.val
  total := by
    exact (Finsupp.sum_subtypeDomain_index (h := fun _ v ↦ v) (v := w.weights)
      (p := (· ∈ w.weights.support)) (fun _ h ↦ h)).trans w.total

theorem map_onActive : StdSimplex.map Subtype.val (onActive w) = w := by
  apply StdSimplex.ext
  rw [StdSimplex.weights_map]
  have h : (onActive w).weights =
      Finsupp.comapDomain (@Subtype.val A (· ∈ w.weights.support)) w.weights
        Subtype.val_injective.injOn := by
    ext
    rfl
  rw [h]
  exact Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩

end Support

variable {A B : Type} [Fintype A] [LinearOrder A] [Nonempty A]
  [Fintype B] [LinearOrder B] [Nonempty B] {n : ℕ}

/-- Dimension of the formal simplex on an ordered finite set. -/
abbrev degree (A : Type) [Fintype A] := Fintype.card A - 1

/-- The canonical enumeration by the vertices of a standard simplex. -/
def order (A : Type) [Fintype A] [LinearOrder A] [Nonempty A] :
    Fin (degree A + 1) ≃o A :=
  Fintype.orderIsoFinOfCardEq A (Nat.sub_add_cancel (Fintype.card_pos (α := A))).symm

/-- The affine simplex with the specified vertices, in order. -/
def span (a : A → Simplex n) : Affine (degree A) n :=
  StdSimplex.affineMapMk (a ∘ order A)

theorem span_single (a : A → Simplex n) (i : Fin (degree A + 1)) :
    span a (.single i) = a (order A i) :=
  StdSimplex.affineMapMk_single _ _

/-- The simplicial operator associated with a monotone map of ordered families. -/
def operator (f : A → B) (hf : Monotone f) : ⦋degree A⦌ ⟶ ⦋degree B⦌ :=
  SimplexCategory.mkHom ⟨(order B).symm ∘ f ∘ order A,
    (order B).symm.monotone.comp (hf.comp (order A).monotone)⟩

theorem span_comp (a : B → Simplex n) (f : A → B) (hf : Monotone f) :
    span (a ∘ f) = (span a).comp (StdSimplex.affineMap (operator f hf)) := by
  apply StdSimplex.affineMap_ext
  intro i
  change span (a ∘ f) (.single i) = span a (StdSimplex.map (operator f hf) (.single i))
  rw [StdSimplex.map_single, span_single, span_single]
  exact congrArg a ((order B).apply_symm_apply _).symm

theorem order_map (w : StdSimplex ℝ A) (f : A → B) (hf : Monotone f) :
    StdSimplex.map (operator f hf) (StdSimplex.map (order A).symm w) =
      StdSimplex.map (order B).symm (StdSimplex.map f w) := by
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
  apply congrArg (fun g ↦ StdSimplex.map g w)
  funext i
  exact congrArg ((order B).symm ∘ f) ((order A).apply_symm_apply i)

end EtaleHomotopy.Grid

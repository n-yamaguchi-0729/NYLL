/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Collar

/-!
# Top face and complementary faces of the cube

A map on the cubical boundary which is constant off the top face is
determined by a based cube. The definitions also cover a zero-dimensional
top face, whose boundary is empty.
-/

@[expose] public section

noncomputable section

open scoped unitInterval

namespace EtaleHomotopy.CellLift

/-- Cubical coordinates. -/
abbrev Box (n : ℕ) := Fin n → I

/-- Boundary of the cube of dimension `n + 1`. -/
abbrev Surface (n : ℕ) := Cube.boundary (Fin (n + 1))

namespace Surface

variable {n : ℕ}

/-- A point of the cube with first coordinate `s` and remaining coordinates `x`. -/
def join (s : I) (x : Box n) : Box (n + 1) := Fin.cons s x

/-- Forget the first coordinate. -/
def tail (x : Box (n + 1)) : Box n := fun i ↦ x i.succ

@[fun_prop]
theorem continuous_join {K : Type*} [TopologicalSpace K] {s : K → I} {x : K → Box n}
    (hs : Continuous s) (hx : Continuous x) : Continuous (fun k ↦ join (s k) (x k)) :=
  Continuous.finCons (A := fun _ ↦ I) hs hx

@[fun_prop]
theorem continuous_tail : Continuous (tail (n := n)) :=
  continuous_pi fun i ↦ continuous_apply i.succ

theorem join_head (x : Box (n + 1)) : join (x 0) (tail x) = x := Fin.cons_self_tail x

theorem head_join (s : I) (x : Box n) : join s x 0 = s := rfl

theorem tail_join (s : I) (x : Box n) : tail (join s x) = x := rfl

theorem mem_iff (z : Box (n + 1)) :
    z ∈ Surface n ↔ z 0 = 0 ∨ z 0 = 1 ∨ tail z ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j hj ↦ Or.inr (Or.inr ⟨j, hj⟩)) i
    exact fun h ↦ h.imp_right Or.inl
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨i.succ, hi⟩

theorem join_mem {s : I} {x : Box n}
    (h : s = 0 ∨ s = 1 ∨ x ∈ Cube.boundary (Fin n)) : join s x ∈ Surface n := by
  rw [mem_iff, head_join, tail_join]
  exact h

/-- All faces except the top. -/
def side (n : ℕ) : Set (Surface n) :=
  {z | z.val 0 = 0 ∨ tail z.val ∈ Cube.boundary (Fin n)}

theorem isClosed_side (n : ℕ) : IsClosed (side n) := by
  have hb : IsClosed (Cube.boundary (Fin n)) := by
    change IsClosed {x : Box n | ∃ i, x i = 0 ∨ x i = 1}
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i ↦
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  exact (isClosed_eq ((continuous_apply 0).comp continuous_subtypeVal) continuous_const).union
    (hb.preimage (continuous_tail.comp continuous_subtypeVal))

/-- Parametrization of the top face. -/
def top : C(Box n, Surface n) :=
  ⟨fun x ↦ ⟨join 1 x, join_mem (Or.inr (Or.inl rfl))⟩, by fun_prop⟩

theorem top_tail {z : Surface n} (h : z.val 0 = 1) : top (tail z.val) = z :=
  Subtype.ext ((congrArg (fun t ↦ join t (tail z.val)) h.symm).trans (join_head z.val))

theorem top_mem_side {x : Box n} (hx : x ∈ Cube.boundary (Fin n)) : top x ∈ side n :=
  Or.inr (show tail (join 1 x) ∈ Cube.boundary (Fin n) by rw [tail_join]; exact hx)

/-- Every point belongs to the top face or a complementary face. -/
theorem cases_point (z : Surface n) : z.val 0 = 1 ∨ z ∈ side n := by
  rcases (mem_iff z.val).mp z.property with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- Distinguished point at the origin. -/
def origin (n : ℕ) : Surface n := ⟨join 0 0, join_mem (Or.inl rfl)⟩

theorem origin_side (n : ℕ) : origin n ∈ side n := Or.inl rfl

end Surface

end EtaleHomotopy.CellLift

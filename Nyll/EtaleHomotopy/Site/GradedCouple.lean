/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.NegativeColumns
public import Nyll.EtaleHomotopy.Site.FirstQuadrant

/-!
# The graded exact couple of a first quadrant system

Combine horizontal and vertical extension to obtain a genuine
bigraded exact couple. Its abutment groups recover the original
groups in column zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace InitialCouple

open ExactCouple

variable (C : InitialCouple.{u})

/-- Bidegree indexing for the internal groups. -/
abbrev D' (x : Grade) := C.internal x.1 x.2

/-- Bidegree indexing for the first page. -/
abbrev E' (x : Grade) := C.pageGroup x.1 x.2

/-- Regard the vertical map as a map between any two specified degrees. -/
def i' {x y : Grade} (h : lower x = y) : C.D' x →+ C.D' y :=
  (eqToHom (congrArg C.D' (show (y.1, x.2 + 1) = y by
    subst y; rfl))).hom.comp ((C.vertical y.1 x.2).comp
      (eqToHom (congrArg C.D' (show x = (y.1 + 1, x.2) by
        subst y; ext <;> simp only [lower, sub_add_cancel]))).hom)

/-- Regard the connecting arrow as a map between any two specified degrees. -/
def k' {x y : Grade} (h : next 1 x = y) : C.E' x →+ C.D' y :=
  (eqToHom (congrArg C.D' (show (x.1 + 1, x.2) = y by
    subst y
    ext <;> simp only [next, Prod.fst_add, Prod.snd_add, sub_self, add_zero]))).hom.comp
      (C.connecting x.1 x.2)

theorem next_one (p q : ℤ) : next 1 (p, q) = (p + 1, q) := by
  ext <;> simp only [next, Prod.fst_add, Prod.snd_add, sub_self, add_zero]

theorem lower_succ (p q : ℤ) : lower (p + 1, q) = (p, q + 1) := by
  ext <;> simp only [lower, add_sub_cancel_right]

/-- The exact couple supported on the first quadrant. -/
def couple : ExactCouple.{u} 1 where
  D := C.D'
  E := C.E'
  i := C.i'
  j x := C.horizontal x.1 x.2
  k := C.k'
  ij {x y} h := by
    obtain ⟨p, q, rfl⟩ : ∃ p q : ℤ, x = (p + 1, q) :=
      ⟨x.1 - 1, x.2, by rw [sub_add_cancel]⟩
    obtain rfl := (lower_succ p q).symm.trans h
    exact C.vertical_horizontal p q
  jk {x y} h := by
    obtain ⟨p, q⟩ := x
    obtain rfl := (next_one p q).symm.trans h
    exact C.horizontal_connecting p q
  ki {x y z} h g := by
    obtain ⟨p, q⟩ := x
    obtain rfl := (next_one p q).symm.trans h
    obtain rfl := (lower_succ p q).symm.trans g
    exact C.connecting_vertical p q

/-- This extension to integer degrees has first quadrant support. -/
theorem firstQuadrant : C.couple.FirstQuadrant where
  D x h := by
    obtain ⟨p, q⟩ := x
    change q < 0 at h
    cases p with
    | ofNat p => exact pad_negative _ h
    | negSucc p => exact pad_negative (C.D 0) (q := q + Int.negSucc p) (by omega)
  E x h := by
    obtain ⟨p, q⟩ := x
    change p < 0 ∨ q < 0 at h
    cases p with
    | ofNat p =>
      exact pad_negative (C.E p) (q := q)
        (h.resolve_left (not_lt.mpr (Int.natCast_nonneg p)))
    | negSucc p => exact inferInstanceAs (Subsingleton (ULift.{u} PUnit.{1}))

end InitialCouple

end EtaleHomotopy

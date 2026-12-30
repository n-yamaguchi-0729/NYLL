/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.GradedCouple
public import Nyll.EtaleHomotopy.Site.CoupleHom

/-!
# Maps of initial exact couples

A map of systems indexed by nonnegative bidegrees extends canonically
through both zero paddings. On each diagonal in negative columns use
the map from column zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace InitialCouple

/-- A morphism of exact couples in the original nonnegative indices. -/
structure Hom (C C' : InitialCouple.{u}) where
  /-- Internal maps. -/
  D : ∀ p q, C.D p q →+ C'.D p q
  /-- First page maps. -/
  E : ∀ p q, C.E p q →+ C'.E p q
  /-- Compatibility with connecting homomorphisms. -/
  comm_i : ∀ p q a, D p (q + 1) (C.i p q a) = C'.i p q (D (p + 1) q a)
  /-- Compatibility with maps to the first page. -/
  comm_j : ∀ p q a, E p q (C.j p q a) = C'.j p q (D p q a)
  /-- Compatibility with maps out of the first page. -/
  comm_k : ∀ p q a, D (p + 1) q (C.k p q a) = C'.k p q (E p q a)

namespace Hom

noncomputable section

variable {C C' : InitialCouple.{u}} (f : Hom C C')

/-- Extend the internal morphism in each row by zero. -/
def rowD (p : ℕ) : ∀ q : ℤ, C.rowD p q →+ C'.rowD p q
  | .ofNat q => f.D p q
  | .negSucc _ => 0

/-- Extend the page morphism in each row by zero. -/
def rowE (p : ℕ) : ∀ q : ℤ, C.rowE p q →+ C'.rowE p q
  | .ofNat q => f.E p q
  | .negSucc _ => 0

/-- Extend the internal morphism constantly along each diagonal. -/
def internal : ∀ p q : ℤ, C.internal p q →+ C'.internal p q
  | .ofNat p, q => f.rowD p q
  | .negSucc p, q => f.rowD 0 (q + Int.negSucc p)

/-- Extend the page morphism in each column by zero. -/
def pageGroup : ∀ p q : ℤ, C.pageGroup p q →+ C'.pageGroup p q
  | .ofNat p, q => f.rowE p q
  | .negSucc _, _ => 0

theorem rowD_cast {i j : ℤ} (h : i = j) (a : C.rowD 0 i) :
    f.rowD 0 j ((eqToHom (congrArg (C.rowD 0) h)).hom a) =
      (eqToHom (congrArg (C'.rowD 0) h)).hom (f.rowD 0 i a) := by
  subst j
  rfl

theorem comm_vertical (p q : ℤ) (a : C.internal (p + 1) q) :
    f.internal p (q + 1) (C.vertical p q a) =
      C'.vertical p q (f.internal (p + 1) q a) := by
  cases p with
  | ofNat p =>
    cases q with
    | ofNat q => exact f.comm_i p q a
    | negSucc q =>
      change f.rowD p _ 0 = 0
      exact map_zero _
  | negSucc p =>
    cases p with
    | zero => exact f.rowD_cast (i := q) (j := q + 1 + Int.negSucc 0) (by omega) a
    | succ p =>
      exact f.rowD_cast (i := q + Int.negSucc p)
        (j := q + 1 + Int.negSucc (p + 1)) (by omega) a

theorem comm_horizontal (p q : ℤ) (a : C.internal p q) :
    f.pageGroup p q (C.horizontal p q a) = C'.horizontal p q (f.internal p q a) := by
  cases p with
  | ofNat p =>
    cases q with
    | ofNat q => exact f.comm_j p q a
    | negSucc _ => rfl
  | negSucc _ => rfl

theorem comm_connecting (p q : ℤ) (a : C.pageGroup p q) :
    f.internal (p + 1) q (C.connecting p q a) =
      C'.connecting p q (f.pageGroup p q a) := by
  cases p with
  | ofNat p =>
    cases q with
    | ofNat q => exact f.comm_k p q a
    | negSucc _ => rfl
  | negSucc p => exact map_zero (f.internal _ _)

/-- The induced morphism between the extended exact couples. -/
def couple : ExactCouple.Hom C.couple C'.couple where
  D x := f.internal x.1 x.2
  E x := f.pageGroup x.1 x.2
  comm_i {x y} h := by
    obtain ⟨p, q, rfl⟩ : ∃ p q : ℤ, x = (p + 1, q) :=
      ⟨x.1 - 1, x.2, by rw [sub_add_cancel]⟩
    obtain rfl := (lower_succ p q).symm.trans h
    exact f.comm_vertical p q
  comm_j x := f.comm_horizontal x.1 x.2
  comm_k {x y} h := by
    obtain ⟨p, q⟩ := x
    obtain rfl := (next_one p q).symm.trans h
    exact f.comm_connecting p q

end

end Hom

end InitialCouple

end EtaleHomotopy

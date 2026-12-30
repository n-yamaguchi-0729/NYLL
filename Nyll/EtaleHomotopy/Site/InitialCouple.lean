/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ExactCouple

/-!
# Initial exact couples in the first quadrant

An augmented resolution produces cohomology groups only in
nonnegative degrees. To obtain a spectral sequence indexed by all
integral bidegrees, we first extend by zero to negative rows.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

/-- An exact couple in nonnegative bidegrees before extension by zero.
The bottom edge condition is necessary for exactness after extending. -/
structure InitialCouple where
  /-- Groups at the objects of cycles. -/
  D : ℕ → ℕ → Ab.{u}
  /-- Groups at resolution terms. -/
  E : ℕ → ℕ → Ab.{u}
  /-- Connecting map. -/
  i : ∀ p q, D (p + 1) q →+ D p (q + 1)
  /-- Map into the page. -/
  j : ∀ p q, D p q →+ E p q
  /-- Map back to the internal groups. -/
  k : ∀ p q, E p q →+ D (p + 1) q
  /-- Exactness between the connecting map and the page map. -/
  ij : ∀ p q, Function.Exact (i p q) (j p (q + 1))
  /-- Exactness on the bottom edge. -/
  j_zero : ∀ p, Function.Injective (j p 0)
  /-- Exactness at the page. -/
  jk : ∀ p q, Function.Exact (j p q) (k p q)
  /-- Exactness before the connecting map. -/
  ki : ∀ p q, Function.Exact (k p q) (i p q)

namespace InitialCouple

/-- The trivial group used outside the original range. -/
abbrev trivialGroup := AddCommGrpCat.of (ULift.{u} PUnit.{1})

variable (C : InitialCouple.{u})

/-- Extend a row index by zero. -/
def pad (L : ℕ → Ab.{u}) : ℤ → Ab.{u}
  | .ofNat q => L q
  | .negSucc _ => trivialGroup

theorem pad_negative (L : ℕ → Ab.{u}) {q : ℤ} (h : q < 0) : Subsingleton (pad L q) := by
  cases q with
  | ofNat q => change (q : ℤ) < 0 at h; omega
  | negSucc q => exact inferInstanceAs (Subsingleton (ULift.{u} PUnit.{1}))

/-- Internal groups in any row and in nonnegative columns. -/
abbrev rowD (p : ℕ) := pad (C.D p)

/-- Page groups in any row and in nonnegative columns. -/
abbrev rowE (p : ℕ) := pad (C.E p)

/-- Connecting morphism after row extension. -/
def rowI (p : ℕ) : ∀ q : ℤ, C.rowD (p + 1) q →+ C.rowD p (q + 1)
  | .ofNat q => C.i p q
  | .negSucc _ => 0

/-- Map to the page after row extension. -/
def rowJ (p : ℕ) : ∀ q : ℤ, C.rowD p q →+ C.rowE p q
  | .ofNat q => C.j p q
  | .negSucc _ => 0

/-- Map to the next column after row extension. -/
def rowK (p : ℕ) : ∀ q : ℤ, C.rowE p q →+ C.rowD (p + 1) q
  | .ofNat q => C.k p q
  | .negSucc _ => 0

private theorem exact_trivial {A B M : Ab.{u}} [Subsingleton B]
    (f : A →+ B) (g : B →+ M) : Function.Exact f g := by
  intro b
  rw [Subsingleton.elim b 0, map_zero]
  exact iff_of_true rfl ⟨0, map_zero _⟩

theorem rowIJ (p : ℕ) (q : ℤ) :
    Function.Exact (C.rowI p q) (C.rowJ p (q + 1)) := by
  cases q with
  | ofNat q => exact C.ij p q
  | negSucc q =>
    cases q with
    | zero =>
      intro a
      change C.j p 0 a = 0 ↔ ∃ b, (0 : C.rowD (p + 1) (-1) →+ C.D p 0) b = a
      constructor
      · intro h
        exact ⟨0, (C.j_zero p (h.trans (map_zero _).symm)).symm⟩
      · rintro ⟨b, rfl⟩
        exact map_zero _
    | succ q =>
      have := pad_negative (C.D p) (q := Int.negSucc (q + 1) + 1) (by omega)
      exact exact_trivial _ _

theorem rowJK (p : ℕ) (q : ℤ) : Function.Exact (C.rowJ p q) (C.rowK p q) := by
  cases q with
  | ofNat q => exact C.jk p q
  | negSucc q =>
    have := pad_negative (C.E p) (q := Int.negSucc q) (by omega)
    exact exact_trivial _ _

theorem rowKI (p : ℕ) (q : ℤ) : Function.Exact (C.rowK p q) (C.rowI p q) := by
  cases q with
  | ofNat q => exact C.ki p q
  | negSucc q =>
    have := pad_negative (C.D (p + 1)) (q := Int.negSucc q) (by omega)
    exact exact_trivial _ _

end InitialCouple

end EtaleHomotopy

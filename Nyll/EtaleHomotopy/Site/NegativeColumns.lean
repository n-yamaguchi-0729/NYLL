/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.InitialCouple

/-!
# Exactness at negative columns

The page vanishes to the left. The internal group in a negative column
is the column-zero group of the same total degree. Thus the internal
maps with negative target columns are isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace InitialCouple

noncomputable section

variable (C : InitialCouple.{u})

/-- Extend the internal groups constantly along each diagonal on the left. -/
def internal : ℤ → ℤ → Ab.{u}
  | .ofNat p, q => C.rowD p q
  | .negSucc p, q => C.rowD 0 (q + Int.negSucc p)

/-- Extend page groups by zero on the left. -/
def pageGroup : ℤ → ℤ → Ab.{u}
  | .ofNat p, q => C.rowE p q
  | .negSucc _, _ => trivialGroup

theorem internal_negative (p : ℕ) (q : ℤ) :
    C.internal (Int.negSucc p + 1) q = C.internal (Int.negSucc p) (q + 1) := by
  cases p with
  | zero =>
    change C.rowD 0 q = C.rowD 0 (q + 1 + Int.negSucc 0)
    congr 1
    omega
  | succ p =>
    have h : Int.negSucc (p + 1) + 1 = Int.negSucc p := by omega
    rw [h]
    change C.rowD 0 (q + Int.negSucc p) = C.rowD 0 (q + 1 + Int.negSucc (p + 1))
    congr 1
    omega

/-- The internal map in all columns. -/
def vertical : ∀ p q : ℤ, C.internal (p + 1) q →+ C.internal p (q + 1)
  | .ofNat p, q => C.rowI p q
  | .negSucc p, q => (eqToIso (C.internal_negative p q)).addCommGroupIsoToAddEquiv.toAddMonoidHom

/-- The degree-zero map in all columns. -/
def horizontal : ∀ p q : ℤ, C.internal p q →+ C.pageGroup p q
  | .ofNat p, q => C.rowJ p q
  | .negSucc _, _ => 0

/-- The remaining map in all columns. -/
def connecting : ∀ p q : ℤ, C.pageGroup p q →+ C.internal (p + 1) q
  | .ofNat p, q => C.rowK p q
  | .negSucc _, _ => 0

theorem vertical_horizontal (p q : ℤ) :
    Function.Exact (C.vertical p q) (C.horizontal p (q + 1)) := by
  cases p with
  | ofNat p => exact C.rowIJ p q
  | negSucc p =>
    intro a
    exact iff_of_true rfl
      ((eqToIso (C.internal_negative p q)).addCommGroupIsoToAddEquiv.surjective a)

theorem horizontal_connecting (p q : ℤ) :
    Function.Exact (C.horizontal p q) (C.connecting p q) := by
  cases p with
  | ofNat p => exact C.rowJK p q
  | negSucc p =>
    intro a
    have : Subsingleton (C.pageGroup (Int.negSucc p) q) :=
      inferInstanceAs (Subsingleton (ULift.{u} PUnit.{1}))
    exact iff_of_true rfl ⟨0, Subsingleton.elim _ _⟩

theorem connecting_vertical (p q : ℤ) :
    Function.Exact (C.connecting p q) (C.vertical p q) := by
  cases p with
  | ofNat p => exact C.rowKI p q
  | negSucc p =>
    intro a
    constructor
    · intro ha
      exact ⟨0, ((eqToIso (C.internal_negative p q)).addCommGroupIsoToAddEquiv.injective
        (ha.trans (map_zero (C.vertical _ _)).symm)).symm⟩
    · rintro ⟨_, rfl⟩
      exact map_zero _

end

end InitialCouple

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Graded exact couples

We use a cohomological convention. On page `r` the two maps out of
the exact couple have degrees `(0,0)` and `(r,1-r)`, and the internal
map has degree `(-1,1)`. Recording endpoints in the type of each map
allows us to work with all bidegrees, including the boundary of the
first quadrant.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

/-- A bidegree in a cohomological spectral sequence. -/
abbrev Grade := ℤ × ℤ

/-- Index of the target of the internal map. -/
def lower (x : Grade) : Grade := (x.1 - 1, x.2 + 1)

/-- Index mapping to `x` by the internal map. -/
def upper (x : Grade) : Grade := (x.1 + 1, x.2 - 1)

/-- Index of the outgoing differential. -/
def next (r : ℤ) (x : Grade) : Grade := x + (r, 1 - r)

/-- Index of the incoming differential. -/
def prev (r : ℤ) (x : Grade) : Grade := x - (r, 1 - r)

@[simp] theorem lower_upper (x : Grade) : lower (upper x) = x := by
  ext <;> simp only [lower, upper, add_sub_cancel_right, sub_add_cancel]

@[simp] theorem upper_lower (x : Grade) : upper (lower x) = x := by
  ext <;> simp only [lower, upper, add_sub_cancel_right, sub_add_cancel]

@[simp] theorem next_prev (r : ℤ) (x : Grade) : next r (prev r x) = x :=
  sub_add_cancel _ _

@[simp] theorem prev_next (r : ℤ) (x : Grade) : prev r (next r x) = x :=
  add_sub_cancel_right _ _

theorem next_lower {r : ℤ} {x y : Grade} (h : next (r + 1) x = y) :
    next r x = lower y := by
  subst y
  ext <;> simp only [next, lower, Prod.fst_add, Prod.snd_add] <;> omega

end ExactCouple

open ExactCouple

/-- An exact couple whose differential has bidegree `(r,1-r)`. The maps
are additive homomorphisms of graded abelian groups. -/
structure ExactCouple (r : ℤ) where
  /-- Internal groups. -/
  D : Grade → Ab.{u}
  /-- Terms of the page. -/
  E : Grade → Ab.{u}
  /-- Internal map of degree `(-1,1)`. -/
  i : ∀ {x y}, lower x = y → (D x →+ D y)
  /-- Map of degree zero from the internal groups to the page. -/
  j : ∀ x, D x →+ E x
  /-- Map from the page to the internal groups. -/
  k : ∀ {x y}, next r x = y → (E x →+ D y)
  /-- Exactness at the source of `j`. -/
  ij : ∀ {x y} (h : lower x = y) (a : D y), j y a = 0 ↔ ∃ b, i h b = a
  /-- Exactness at the source of `k`. -/
  jk : ∀ {x y} (h : next r x = y) (a : E x), k h a = 0 ↔ ∃ b, j x b = a
  /-- Exactness at the source of `i`. -/
  ki : ∀ {x y z} (h : next r x = y) (g : lower y = z) (a : D y),
    i g a = 0 ↔ ∃ b, k h b = a

namespace ExactCouple

variable {r : ℤ} (C : ExactCouple.{u} r) {x y z : Grade}

theorem j_i (h : lower x = y) (a : C.D x) : C.j y (C.i h a) = 0 :=
  (C.ij h _).mpr ⟨a, rfl⟩

theorem k_j (h : next r x = y) (a : C.D x) : C.k h (C.j x a) = 0 :=
  (C.jk h _).mpr ⟨a, rfl⟩

theorem i_k (h : next r x = y) (g : lower y = z) (a : C.E x) : C.i g (C.k h a) = 0 :=
  (C.ki h g _).mpr ⟨a, rfl⟩

/-- The differential determined by the exact couple. -/
def δ (h : next r x = y) : C.E x →+ C.E y := (C.j y).comp (C.k h)

theorem δ_δ (h : next r x = y) (g : next r y = z) (a : C.E x) :
    C.δ g (C.δ h a) = 0 := by
  simp only [δ, AddMonoidHom.comp_apply, C.k_j, map_zero]

end ExactCouple

end EtaleHomotopy

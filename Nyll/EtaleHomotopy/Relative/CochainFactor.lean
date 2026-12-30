/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Vanishing from a factorization in two degrees

To show a cochain map induces zero on Hⁿ⁺¹, it suffices for it to factor
through an acyclic complex with a cochain pullback defined in degrees
n and n+1. This needs no extension of the second pullback to the rest
of the complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace EtaleHomotopy

variable {A : Type*} [Category* A] [Abelian A] {K L M : CochainComplex A ℕ}

/-- If the first map kills cocycles modulo boundaries, this remains true
after a factorization involving only two consecutive degrees. -/
theorem homologyMap_eq_zero_of_degree_factor (n : ℕ) (a : K ⟶ M) (b : K ⟶ L)
    (r : L.X n ⟶ M.X n) (s : L.X (n + 1) ⟶ M.X (n + 1))
    (h : b.f (n + 1) ≫ s = a.f (n + 1))
    (d : r ≫ M.d n (n + 1) = L.d n (n + 1) ≫ s)
    (lift : ∀ (R : A) (z : R ⟶ L.X (n + 1)), z ≫ L.d (n + 1) (n + 2) = 0 →
      ∃ y : R ⟶ L.X n, y ≫ L.d n (n + 1) = z) :
    homologyMap a (n + 1) = 0 := by
  have hz : (K.iCycles (n + 1) ≫ b.f (n + 1)) ≫ L.d (n + 1) (n + 2) = 0 := by
    rw [Category.assoc, b.comm, iCycles_d_assoc, zero_comp]
  obtain ⟨y, hy⟩ := lift _ _ hz
  have e : cyclesMap a (n + 1) = (y ≫ r) ≫ M.toCycles n (n + 1) := by
    apply (cancel_mono (M.iCycles (n + 1))).mp
    rw [cyclesMap_i, Category.assoc, toCycles_i, Category.assoc, d, ← Category.assoc y,
      hy, Category.assoc, h]
  apply (cancel_epi (K.homologyπ (n + 1))).mp
  rw [homologyπ_naturality, e, Category.assoc, toCycles_comp_homologyπ, comp_zero, comp_zero]

end EtaleHomotopy

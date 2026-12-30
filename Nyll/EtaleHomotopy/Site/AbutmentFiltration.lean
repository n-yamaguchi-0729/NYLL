/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.IteratedInternal

/-!
# The filtration on the abutment

The `p`-th subgroup in total degree `n` is the image of the internal
map iterated `p` times. On a first quadrant couple this filtration
starts with the whole group and is zero after `n+1` steps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

noncomputable section

variable (C : ExactCouple.{u} 1)

/-- The bidegree in column `p` of the diagonal of total degree `n`. -/
def diagonal (n p : ℕ) : Grade := (p, (n : ℤ) - p)

theorem lower_diagonal (n p : ℕ) : lower (diagonal n (p + 1)) = diagonal n p := by
  ext <;> simp only [lower, diagonal, Nat.cast_add, Nat.cast_one] <;> omega

/-- The target in total degree `n`. -/
abbrev target (n : ℕ) := C.D (diagonal n 0)

/-- Composite of the internal maps down to column zero. -/
def toTarget (n : ℕ) : ∀ p, C.D (diagonal n p) →+ C.target n
  | 0 => AddMonoidHom.id _
  | p + 1 => (toTarget n p).comp (C.i (lower_diagonal n p))

/-- Decreasing filtration of the target. -/
def filtration (n p : ℕ) : AddSubgroup (C.target n) := (C.toTarget n p).range

theorem filtration_antitone (n : ℕ) : Antitone (C.filtration n) := by
  apply antitone_nat_of_succ_le
  intro p x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨C.i (lower_diagonal n p) a, rfl⟩

@[simp]
theorem filtration_zero (n : ℕ) : C.filtration n 0 = ⊤ :=
  top_unique (fun x _ ↦ ⟨x, rfl⟩)

/-- The next term regarded as a subgroup of the current term. -/
abbrev nextTerm (n p : ℕ) : AddSubgroup (C.filtration n p) :=
  (C.filtration n (p + 1)).comap (C.filtration n p).subtype

/-- The associated graded group in the given total degree and column. -/
abbrev graded (n p : ℕ) := C.filtration n p ⧸ C.nextTerm n p

variable {C}

theorem FirstQuadrant.filtration_eq_bot (h : C.FirstQuadrant) (n p : ℕ) (hp : n < p) :
    C.filtration n p = ⊥ := by
  have := h.D (diagonal n p) (by change (n : ℤ) - p < 0; omega)
  apply bot_unique
  rintro _ ⟨a, rfl⟩
  rw [Subsingleton.elim a 0, map_zero]
  exact AddSubgroup.zero_mem _

/-- Once the iteration count reaches the column, projection to the
internal group kills precisely the kernel of the map to the target. -/
theorem FirstQuadrant.internal_zero_iff (h : C.FirstQuadrant) (n p t : ℕ) (ht : p ≤ t)
    (a : C.D (diagonal n p)) :
    C.internal t _ a = 0 ↔ C.toTarget n p a = 0 := by
  induction p generalizing t with
  | zero => exact h.internal_zero t _ (by exact le_rfl) a
  | succ p ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [internal_succ_zero _ _ (lower_diagonal n p)]
      exact ih t (by omega) _

end

end ExactCouple

end EtaleHomotopy

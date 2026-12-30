/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.SequentialExact
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.Basic

/-!
# A uniform exponent for the cokernels of the projections

If the kernel of reduction to level zero is supplied by the preceding
level, the stable image at level zero already controls every level.
This gives a bound independent of the level, even when the transitions
are not surjective.
-/

public section

universe u

namespace EtaleCohomology.Classical

variable {A : ℕ → Type u} [∀ r, AddCommGroup (A r)]
    {p : ∀ r, A (r + 1) →+ A r}

/-- Lift one fixed multiple of every element at every level. The map
from the preceding level need only carry compatible elements into
compatible elements, as guaranteed here by the scalar composite. -/
theorem exists_uniform_projection_multiple [∀ r, Finite (A r)] (ℓ : ℕ)
    (q : ∀ r, A r →+ A 0) (hq : q 0 = AddMonoidHom.id _)
    (hp : ∀ r x, q r (p r x) = q (r + 1) x)
    (he : ∀ r x, q (r + 1) x = 0 →
      ∃ (j : A r →+ A (r + 1)) (k : ℕ), (∀ z, j (p r z) = k • z) ∧
        ∃ y, j y = x)
    (ha : ∀ r (x : A r), ℓ ^ (r + 1) • x = 0) :
    ∃ a : ℕ, ∀ r (x : A r), ∃ z : sequentialLimit A p, z.val r = ℓ ^ a • x := by
  let P := fun r x => ∃ z : sequentialLimit A p, z.val 0 = q r x
  have hP (r : ℕ) (_ : 0 ≤ r) (x : A (r + 1)) (h : P r (p r x)) : P (r + 1) x := by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hz.trans (hp r x)⟩
  obtain ⟨a, _, h⟩ := exists_level_of_forall_sections (p := p) 0 P hP
    (fun z => ⟨z, by rw [hq]; rfl⟩)
  have hall (r : ℕ) (hr : a ≤ r) (x : A r) : P r x := by
    induction hr with
    | refl => exact h x
    | step _ ih => exact hP _ (Nat.zero_le _) _ (ih _)
  have hqz (z : sequentialLimit A p) (r : ℕ) : q r (z.val r) = z.val 0 := by
    induction r with
    | zero => rw [hq]; rfl
    | succ r ih => rw [← hp, z.property, ih]
  refine ⟨a + 1, ?_⟩
  intro r
  induction r with
  | zero =>
    intro x
    refine ⟨0, ?_⟩
    have h0 := ha 0 x
    rw [pow_one] at h0
    rw [pow_succ, mul_smul, h0, smul_zero]
    rfl
  | succ r ih =>
    intro x
    by_cases hr : a ≤ r + 1
    · obtain ⟨z, hz⟩ := hall _ hr x
      have hx : q (r + 1) (x - z.val (r + 1)) = 0 := by rw [map_sub, hqz, hz, sub_self]
      obtain ⟨j, k, hj, y, hy⟩ := he r _ hx
      obtain ⟨w, hw⟩ := ih y
      have hw' := hj (w.val (r + 1))
      rw [w.property, hw, map_nsmul, hy, smul_sub] at hw'
      exact ⟨k • w + ℓ ^ (a + 1) • z, (sub_eq_iff_eq_add.mp hw').symm⟩
    · refine ⟨0, ?_⟩
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show r + 1 + 1 ≤ a + 1 by omega)
      rw [hc, pow_add, Nat.mul_comm, mul_smul, ha, smul_zero]
      rfl

end EtaleCohomology.Classical

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card

/-! # Detecting a full cyclic prime-power image at its first nontrivial quotient -/

public section

namespace ProCGroups.FiniteAlgebra

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- Inside a cyclic group, a subgroup of a group of order `p^(k+1)` is the
whole group as soon as it is not contained in the subgroup of order `p^k`.
The application uses the actual cyclotomic image and the two reduction kernels. -/
theorem cyclic_prime_power_subgroup_eq_of_not_le
    {p k : ℕ} (hp : p.Prime) (W C D : Subgroup G)
    (hC : Nat.card C = p ^ (k + 1)) (hD : Nat.card D = p ^ k)
    (hWC : W ≤ C) (hWD : ¬ W ≤ D) : W = C := by
  have hdiv : Nat.card W ∣ p ^ (k + 1) :=
    hC ▸ Subgroup.card_dvd_of_le hWC
  obtain ⟨j, hj, hW⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hkj : k < j := by
    by_contra! hle
    apply hWD
    apply IsCyclic.subgroup_le_iff_card_dvd.mpr
    rw [hW, hD]
    exact Nat.pow_dvd_pow p hle
  have hj' : j = k + 1 := by omega
  apply Subgroup.eq_of_le_of_card_ge hWC
  rw [hC, hW, hj']

end ProCGroups.FiniteAlgebra

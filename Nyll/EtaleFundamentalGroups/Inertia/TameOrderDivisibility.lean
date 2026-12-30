/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.PGroup

/-!
# Prime-to-characteristic divisors survive the wild quotient

The order of a finite p-group divides a power of p. Thus every divisor of
the inertia order coprime to p divides the index of wild inertia. This
converts the actual radical ramification divisibility into finite tame-order
divisibility once the finite inertia cardinality has been supplied.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Inertia

universe u

/-- A divisor prime to p survives quotienting a finite group by any
p-subgroup. Normality is not needed for the index calculation. -/
theorem primeTo_dvd_quotient_card_of_dvd_card_of_isPGroup
    {G : Type u} [Group G] [Finite G]
    (P : Subgroup G) (p n : ℕ) (hP : IsPGroup p P)
    (hn : Nat.Coprime n p) (hdiv : n ∣ Nat.card G) :
    n ∣ Nat.card (G ⧸ P) := by
  obtain ⟨r, hr⟩ := hP.exists_card_dvd_pow
  have hcoprime : Nat.Coprime n (Nat.card P) :=
    Nat.Coprime.of_dvd_right hr (hn.pow_right r)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup P] at hdiv
  exact hcoprime.dvd_of_dvd_mul_right hdiv

end EtaleFundamentalGroups.Inertia

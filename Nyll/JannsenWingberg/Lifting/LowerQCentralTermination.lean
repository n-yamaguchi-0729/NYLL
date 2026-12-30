/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Cohomology.FiniteInvariantCharacter
public import Nyll.JannsenWingberg.Lifting.LowerQCentral

/-! # Termination of the lower `Q`-central series in a finite p-group -/

public section

namespace JannsenWingberg.LowerQCentral

open ClassFieldTower.ProP
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G]

/-- Each nontrivial term has a proper successor if `p` divides `Q`. -/
theorem term_succ_lt_of_ne_bot {p Q j : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hpQ : p ∣ Q) (hj : term (G := G) Q j ≠ ⊥) : term (G := G) Q (j + 1) < term Q j := by
  let N := term (G := G) Q j
  have : N.Normal := term_normal Q j
  obtain ⟨χ, hχ, hInv⟩ := exists_nontrivial_conjugationInvariant_character_finite hG N hj
  let M := χ.ker.map N.subtype
  have hM : term (G := G) Q (j + 1) ≤ M := by
    rw [term_succ]
    refine sup_le ?_ ?_
    · rw [relativePower_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      let a : N := ⟨x, hx⟩
      refine ⟨a ^ Q, MonoidHom.mem_ker.mpr ?_, rfl⟩
      have hp : χ a ^ p = 1 := by
        change p • (χ a).toAdd = 0
        simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      obtain ⟨m, hm⟩ := hpQ
      rw [map_pow, hm, pow_mul, hp, one_pow]
    · apply Subgroup.commutator_le.mpr
      intro x hx g _
      let a : N := ⟨x, hx⟩
      refine ⟨a * (MulAut.conjNormal g a)⁻¹, MonoidHom.mem_ker.mpr ?_, ?_⟩
      · rw [map_mul, map_inv, hInv g a, mul_inv_cancel]
      · change x * (g * x * g⁻¹)⁻¹ = ⁅x, g⁆
        simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]
  apply lt_of_le_not_ge (term_succ_le Q j)
  intro hle
  apply hχ
  apply MonoidHom.ext
  intro a
  change χ a = 1
  obtain ⟨b, hb, hba⟩ := hM (hle a.property)
  have hab : b = a := Subtype.ext hba
  exact MonoidHom.mem_ker.mp (hab ▸ hb)

/-- The lower `Q`-central series of a finite `p`-group terminates if `p` divides `Q`. -/
theorem exists_term_eq_bot {p Q : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hpQ : p ∣ Q) : ∃ j, term (G := G) Q j = ⊥ := by
  classical
  have hCards : ∃ n, ∃ j, Nat.card (term (G := G) Q j) = n := ⟨_, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hCards
  refine ⟨j, ?_⟩
  by_contra hj'
  have hlt := Subgroup.card_lt_of_lt (term_succ_lt_of_ne_bot hG hpQ hj')
  rw [hj] at hlt
  exact (not_lt_of_ge (Nat.find_min' hCards ⟨j + 1, rfl⟩)) hlt

end JannsenWingberg.LowerQCentral

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.FiniteFrattini
public import Nyll.JannsenWingberg.Lifting.LowerQCentral

/-! # The wild image of a finite lift -/

public section

namespace JannsenWingberg.LowerQCentral

open ClassFieldTower.ProP

variable {G : Type*} [Group G] [Finite G]

/-- In a finite `p`-group, all the noninitial terms lie in the Frattini subgroup whenever
`p` divides the chosen power exponent. -/
theorem term_le_frattini {p Q : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hpQ : p ∣ Q) {j : ℕ} (hj : 1 ≤ j) : term (G := G) Q j ≤ frattini G := by
  refine (term_antitone Q hj).trans ?_
  rw [term_succ, term_zero, frattini, Order.radical]
  refine le_iInf (fun M => le_iInf (fun hM => sup_le ?_ ?_))
  · rw [relativePower_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    obtain ⟨a, rfl⟩ := hpQ
    change x ^ (p * a) ∈ M
    rw [Nat.mul_comm p a, pow_mul]
    exact powerSubgroup_le_isCoatom_of_isPGroup hG hM (pow_mem_powerSubgroup p G (x ^ a))
  · exact commutator_le_isCoatom_of_isPGroup hG hM

/-- A homomorphism into a finite wild group is surjective if its reduction to a
noninitial lower central stage is surjective. -/
theorem surjective_of_surjective_mod_term {p Q : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (hpQ : p ∣ Q) {j : ℕ} (hj : 1 ≤ j) {H : Type*} [Group H] (f : H →* G)
    (h : Function.Surjective ((QuotientGroup.mk' (term Q j)).comp f)) :
    Function.Surjective f := by
  let π := QuotientGroup.mk' (term (G := G) Q j)
  have htop : f.range.map π = ⊤ := by
    rw [MonoidHom.map_range, MonoidHom.range_eq_top]
    exact h
  have hsup : f.range ⊔ term Q j = ⊤ := by
    have heq := congrArg (Subgroup.comap π) htop
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at heq
  have hfr : f.range ⊔ frattini G = ⊤ := by
    apply top_unique
    rw [← hsup]
    exact sup_le_sup_left (term_le_frattini hG hpQ hj) _
  exact MonoidHom.range_eq_top.mp (frattini_nongenerating hfr)

end JannsenWingberg.LowerQCentral

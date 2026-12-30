module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Taylor.Taylor

/-!
# Is Confluent Pattern exists eq of lt jet Mult
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Taylor.Proofs.IsConfluentPattern_exists_eq_of_lt_jetMult

open AlgebraicCurve

theorem _root_.AlgebraicCurve.IsConfluentPattern.exists_eq_of_lt_jetMult
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {M : ℕ} {P : Fin M → Place K F} {t : Fin M → F} {e : Fin M → ℕ}
    (hpat : IsConfluentPattern P t e) (i : Fin M) {q : ℕ} (hq : q < jetMult P (P i)) :
    ∃ i', P i' = P i ∧ e i' = q := by
  classical
  let fiber := Finset.univ.filter fun j => P j = P i
  have image_eq : fiber.image e = Finset.range (jetMult P (P i)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      apply Finset.mem_range.mpr
      rw [← (Finset.mem_filter.mp hj).2]
      exact hpat.2.2 j
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · unfold jetMult
        dsimp only [fiber]
        exact le_rfl
      · intro j hj k hk he
        exact hpat.2.1 j k
          ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm) he
  have hq' : q ∈ fiber.image e := by
    rw [image_eq, Finset.mem_range]
    exact hq
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hq'
  exact ⟨j, (Finset.mem_filter.mp hj).2, he⟩

end AlgebraicCurves.Places.Taylor.Proofs.IsConfluentPattern_exists_eq_of_lt_jetMult
end ProofImplementation

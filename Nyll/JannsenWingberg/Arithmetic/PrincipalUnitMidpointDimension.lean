/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitMidpoint
public import Nyll.JannsenWingberg.FiniteAlgebra.FiltrationDimension

/-! # Dimensions of the full and midpoint principal-unit quotients -/

public section

namespace JannsenWingberg.Arithmetic

open ProCGroups.FiniteAlgebra
open scoped BigOperators

/-- A principal-unit filtration with residue-field grades at the retained depths has
total dimension `((p - 1) * k) * f` below the cutoff. Its upper half has half that dimension. -/
theorem finrank_principalUnit_midpoint_of_grades {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (U : ℕ → Submodule F V) (hU : Antitone U)
    (p k f : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (hGrade : ∀ i, 1 ≤ i → i < p * k →
      Module.finrank F (U i ⧸ (U (i + 1)).comap (U i).subtype) = if p ∣ i then 0 else f) :
    let c := p * k
    let h := c / 2 + 1
    let S := U 1 ⧸ (U c).comap (U 1).subtype
    let P := U h ⧸ (U c).comap (U h).subtype
    Module.finrank F S = ((p - 1) * k) * f ∧
      2 * Module.finrank F P = Module.finrank F S := by
  intro c h S P
  have hc : 1 ≤ c := Nat.mul_pos hp.pos hk
  have hh : h ≤ c := by
    change c / 2 + 1 ≤ c
    omega
  have hdim (i : ℕ) (hi : 1 ≤ i) (hic : i ≤ c) :
      Module.finrank F (U i ⧸ (U c).comap (U i).subtype) =
        ((Finset.Ico i c).filter (fun a => ¬ p ∣ a)).card * f := by
    rw [finrank_quotient_eq_sum_filter_grades U hU hic]
    calc
      _ = ∑ a ∈ Finset.Ico i c, if ¬ p ∣ a then f else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha₁, ha₂⟩ := Finset.mem_Ico.mp ha
        rw [hGrade a (hi.trans ha₁) ha₂]
        by_cases hd : p ∣ a
        · rw [ite_eq_left hd, ite_eq_right (not_not_intro hd)]
        · rw [ite_eq_right hd, ite_eq_left hd]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
  have hS := hdim 1 le_rfl hc
  have hP := hdim h (by dsimp only [h]; omega) hh
  have hFilter : ((Finset.Ico h c).filter (fun a => ¬ p ∣ a)) =
      (((Finset.Ico 1 c).filter (fun a => ¬ p ∣ a)).filter (fun a => c < 2 * a)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Ico]
    dsimp only [h]
    constructor <;> intro ha <;> refine ⟨?_, ?_⟩ <;> omega
  have hCount := twice_card_principalUnit_midpoint p k hp hp2
  change 2 * (((Finset.Ico 1 c).filter (fun a => ¬p ∣ a)).filter
    (fun a => c < 2 * a)).card = _ at hCount
  constructor
  · exact hS.trans (congrArg (· * f) (card_principalUnit_nonmultiple_depths p k hp.pos))
  · change 2 * Module.finrank F (U h ⧸ (U c).comap (U h).subtype) =
      Module.finrank F (U 1 ⧸ (U c).comap (U 1).subtype)
    rw [hP, hS, hFilter, ← Nat.mul_assoc, hCount]

end JannsenWingberg.Arithmetic

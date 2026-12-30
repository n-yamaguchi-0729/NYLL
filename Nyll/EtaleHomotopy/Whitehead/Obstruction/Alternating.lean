/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Face

/-!
# Alternating sums of successive differences

If the sum of consecutive terms is prescribed, the alternating sum
condition on the first term says exactly that the last term is prescribed
as well.
-/

@[expose] public section

namespace EtaleHomotopy.Whitehead.Obstruction

variable {G : Type*} [AddCommGroup G]

theorem alternating_iff {n : ℕ} (d v : Fin (n + 1) → G)
    (h : ∀ i : Fin n, d i.castSucc + d i.succ = v i.castSucc) :
    d 0 = ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • v i ↔ d (Fin.last n) = v (Fin.last n) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
    rfl
  | succ n ih =>
    have e := ih (fun i ↦ d i.succ) (fun i ↦ v i.succ) (fun i ↦ h i.succ)
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    have eq : ∀ i : Fin (n + 1), (-1 : ℤ) ^ i.succ.val • v i.succ =
        -((-1 : ℤ) ^ i.val • v i.succ) := by
      intro i
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    simp only [eq, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have h₀ := h 0
    rw [Fin.castSucc_zero] at h₀
    rw [eq_sub_iff_add_eq, ← h₀, add_right_inj]
    exact (eq_comm.trans e)

end EtaleHomotopy.Whitehead.Obstruction

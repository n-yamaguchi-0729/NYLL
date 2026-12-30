module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup

/-!
# Divisor exists is Principal degree eq zero forall mem support add of surgery
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_exists_isPrincipal_degree_eq_zero_forall_mem_support_add_of_surgery

open AlgebraicCurve

theorem
  _root_.AlgebraicCurve.Divisor.exists_isPrincipal_degree_eq_zero_forall_mem_support_add_of_surgery
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (good : Place K F → Prop)
    (surgery : ∀ V₀ : Place K F, ¬ good V₀ →
      ∃ p : Divisor K F, Divisor.IsPrincipal p ∧ p V₀ = -1 ∧ Divisor.degree p = 0 ∧
        ∀ V ∈ p.support, V ≠ V₀ → good V)
    (D : Divisor K F) :
    ∃ e : Divisor K F, Divisor.IsPrincipal e ∧ Divisor.degree e = 0 ∧
      ∀ V ∈ (D + e).support, good V := by
  classical
  -- On the bad places the corrections restrict to negative coordinate vectors.
  have corrections (v : Place K F) : ∃ p : Divisor K F,
      p ∈ Divisor.principal ∧ Divisor.degree p = 0 ∧
      ∀ w, ¬ good w → p w = if w = v then -1 else 0 := by
    by_cases hv : good v
    · refine ⟨0, AddSubgroup.zero_mem _, map_zero _, fun w hw => ?_⟩
      rw [ite_eq_right (show w ≠ v from fun h => hw (h.symm ▸ hv)), zero_apply]
    obtain ⟨p, hp, at_v, deg, away⟩ := surgery v hv
    refine ⟨p, Divisor.mem_principal.mpr hp, deg, fun w hw => ?_⟩
    by_cases h : w = v
    · subst w
      rw [ite_eq_left rfl, at_v]
    · rw [ite_eq_right h]
      by_contra ne
      exact hw (away w (Finsupp.mem_support_iff.mpr ne) h)
  let p := fun v => (corrections v).choose
  have hp (v : Place K F) : p v ∈ Divisor.principal ∧ Divisor.degree (p v) = 0 ∧
      ∀ w, ¬ good w → p v w = if w = v then -1 else 0 := (corrections v).choose_spec
  refine ⟨∑ v ∈ D.support, D v • p v, Divisor.mem_principal.mp ?_, ?_, ?_⟩
  · exact sum_mem fun v _ => AddSubgroup.zsmul_mem _ (hp v).1 _
  · rw [map_sum]
    exact Finset.sum_eq_zero fun v _ => by rw [map_zsmul, (hp v).2.1, smul_zero]
  · intro w hw
    by_contra bad
    apply Finsupp.mem_support_iff.mp hw
    rw [add_apply, sum_apply, Finset.sum_eq_single w]
    · rw [smul_apply, (hp w).2.2 w bad, ite_eq_left rfl, smul_eq_mul, mul_neg_one,
        add_neg_cancel]
    · intro v _ h
      rw [smul_apply, (hp v).2.2 w bad, ite_eq_right (Ne.symm h), smul_zero]
    · intro h
      have zero : D w = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using h
      rw [zero, zero_smul, zero_apply]

end Divisor_exists_isPrincipal_degree_eq_zero_forall_mem_support_add_of_surgery
end AlgebraicCurves.Divisors.Proofs
end ProofImplementation

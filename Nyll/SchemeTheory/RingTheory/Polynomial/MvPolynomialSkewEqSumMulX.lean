/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPolynomial.Ideal
import StacksFrontier.RingTheory.MvPolynomial.VariablesRegular

/-! # Alternating coefficient matrices for polynomial variable relations -/

@[expose] public section

namespace MvPolynomial

/-- Every relation among the variables of a polynomial ring is a sum of the degree-two Koszul
relations, with coefficients recorded in an alternating matrix. -/
theorem exists_skew_eq_sum_mul_X_of_sum_mul_X_eq_zero
    (B : Type*) [CommRing B] {m : ℕ} (c : Fin m → MvPolynomial (Fin m) B)
    (hc : ∑ j, c j * X j = 0) :
    ∃ e : Fin m → Fin m → MvPolynomial (Fin m) B,
      (∀ j k, e j k = -e k j) ∧ (∀ j, e j j = 0) ∧ ∀ j, c j = ∑ k, e j k * X k := by
  classical
  cases m with
  | zero => exact ⟨fun _ _ => 0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n =>
    let A := MvPolynomial (Fin (n + 1)) B
    let f : Fin (n + 1) → A := X
    have hKoszul : Koszul.IsKoszulRegular f :=
      (Koszul.isKoszulRegularOn_self_iff f).mp
        ((Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := A) (f := f)).1
          (isWeaklyRegular_ofFn_X (R := B) n))
    have hspan := (Koszul.isH1Regular_iff_forall f).mp hKoszul.isH1Regular c hc
    change c ∈ Submodule.span A
      (Set.range fun p : Fin (n + 1) × Fin (n + 1) => Koszul.trivRel f p.1 p.2) at hspan
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hspan
    refine ⟨fun j k => a (k, j) - a (j, k), fun j k => ?_, fun j => sub_self _, fun j => ?_⟩
    · rw [neg_sub]
    · change c j = ∑ k, (a (k, j) - a (j, k)) * f k
      calc
        c j = (∑ p : Fin (n + 1) × Fin (n + 1), a p * (if j = p.2 then f p.1 else 0)) -
            (∑ p : Fin (n + 1) × Fin (n + 1), a p * (if j = p.1 then f p.2 else 0)) := by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Koszul.trivRel_apply, mul_sub,
            Finset.sum_sub_distrib] using (congrFun ha j).symm
        _ = (∑ k, a (k, j) * f k) - ∑ k, a (j, k) * f k := by
          refine congrArg₂ (· - ·) ?_ ?_
          · rw [Fintype.sum_prod_type]
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          · rw [Fintype.sum_prod_type_right]
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        _ = ∑ k, (a (k, j) - a (j, k)) * f k := by
          simp only [sub_mul, Finset.sum_sub_distrib]

end MvPolynomial

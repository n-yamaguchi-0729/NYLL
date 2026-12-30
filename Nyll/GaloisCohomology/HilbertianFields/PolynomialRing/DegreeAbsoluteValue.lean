/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# The exponential degree on a polynomial ring

For a nonzero polynomial the value is two to its degree. This works
independently of the characteristic and size of the coefficient field.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields

open Polynomial

variable (K : Type*) [Field K]

open Classical in
/-- The natural-valued absolute value obtained from the place at infinity. -/
def polynomialAbsoluteValue : AbsoluteValue K[X] ℕ where
  toFun f := if f = 0 then 0 else 2 ^ f.natDegree
  nonneg' _ := Nat.zero_le _
  eq_zero' f := by
    split_ifs with h
    · exact iff_of_true rfl h
    exact iff_of_false (pow_ne_zero _ (by decide)) h
  map_mul' f g := by
    by_cases hf : f = 0
    · rw [hf, zero_mul, ite_eq_left rfl, zero_mul]
    by_cases hg : g = 0
    · rw [hg, mul_zero, ite_eq_left rfl, mul_zero]
    rw [ite_eq_right (mul_ne_zero hf hg), ite_eq_right hf, ite_eq_right hg,
      natDegree_mul hf hg, pow_add]
  add_le' f g := by
    by_cases hf : f = 0
    · rw [hf, zero_add, ite_eq_left rfl, zero_add]
    by_cases hg : g = 0
    · rw [hg, add_zero, ite_eq_left rfl, add_zero]
    rw [ite_eq_right hf, ite_eq_right hg]
    split_ifs with h
    · exact Nat.zero_le _
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (natDegree_add_le f g)).trans
    rcases le_total f.natDegree g.natDegree with hfg | hgf
    · rw [max_eq_right hfg]
      exact Nat.le_add_left _ _
    rw [max_eq_left hgf]
    exact Nat.le_add_right _ _

/-- The variable has absolute value two. -/
theorem polynomialAbsoluteValue_X : polynomialAbsoluteValue K X = 2 := by
  classical
  change (if (X : K[X]) = 0 then 0 else 2 ^ (X : K[X]).natDegree) = 2
  rw [ite_eq_right X_ne_zero, natDegree_X, pow_one]

end HilbertianFields

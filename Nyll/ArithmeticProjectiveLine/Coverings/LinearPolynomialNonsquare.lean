/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.FieldTheory.RatFunc.Degree
public import Lean.Elab.Tactic.Omega

/-!
# Linear polynomials are nonsquares in the rational function field

The integer degree of a nonzero square is even, whereas a nonconstant linear polynomial has degree
one.

See [Shimizu and Yamaguchi, *On branched coverings of the projective line over the integers*](https://arxiv.org/abs/2608.15057v1).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ArithmeticProjectiveLine

/-- A nonconstant linear polynomial is not the square of a rational function. -/
theorem linearPolynomial_ne_square_ratFunc {K : Type*} [Field K]
    (a b : K) (ha : a ≠ 0) (r : RatFunc K) :
    algebraMap K[X] (RatFunc K) (C a * X + C b) ≠ r ^ 2 := by
  intro h
  have hdegree : RatFunc.intDegree (r ^ 2) = 1 := by
    simpa only [RatFunc.intDegree_polynomial, natDegree_linear ha, Int.ofNat_one] using
      congrArg RatFunc.intDegree h.symm
  have hr : r ≠ 0 := by
    intro hr
    rw [hr, zero_pow (by decide : (2 : ℕ) ≠ 0), RatFunc.intDegree_zero] at hdegree
    omega
  rw [pow_two, RatFunc.intDegree_mul hr hr] at hdegree
  omega

end ArithmeticProjectiveLine

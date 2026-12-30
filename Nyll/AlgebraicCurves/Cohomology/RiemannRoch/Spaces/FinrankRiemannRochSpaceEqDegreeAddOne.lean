/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalFinrankRiemannRochSpace
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Rank of sections of an effective rational divisor -/

public section

namespace AlgebraicCurve

theorem finrank_riemannRochSpace_eq_degree_add_one_of_ringEquiv_ratFunc
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (e : RatFunc k ≃+* F) (he : ∀ c : k, e (algebraMap k (RatFunc k) c) = algebraMap k F c)
    (E : Divisor k F) (hE : 0 ≤ E) :
    (Module.finrank k (riemannRochSpace E) : ℤ) = E.degree + 1 := by
  have := (rational_model e he).1
  have nonnegative := Divisor.degree_nonneg_of_nonneg (D := E) hE
  rw [(finiteDimensional_and_finrank_riemannRochSpace_of_ringEquiv_ratFunc e he E).2,
    Int.toNat_of_nonneg (by omega)]

end AlgebraicCurve

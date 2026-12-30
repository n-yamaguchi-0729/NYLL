/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

/-! # Recovering the local degree sum from the degree of a pulled back point -/

public section

namespace AlgebraicCurve

theorem sumRamificationInertia_of_fundamentalIdentity
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [Algebra.IsIntegral F F'] [HasPrincipalDivisors K F']
    [FundamentalIdentity K F F']
    (hdeg : ∀ v : Place K F, v.deg ≠ 0) : SumRamificationInertia K F F' := by
  constructor
  intro v
  have nonzero : (v.deg : ℤ) ≠ 0 := by exact_mod_cast hdeg v
  apply mul_right_cancel₀ nonzero
  calc
    _ = Divisor.degree (Divisor.pushforward F
        (Divisor.pullback F' (Finsupp.single v (1 : ℤ)))) := by
      rw [Divisor.pullback_single, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Divisor.pushforward_single, Divisor.degree_single, Place.mem_fiber.mp hw, one_mul]
    _ = _ := by
      rw [Divisor.degree_pushforward, Divisor.degree_pullback_single, Divisor.degree_single,
        one_mul]

end AlgebraicCurve

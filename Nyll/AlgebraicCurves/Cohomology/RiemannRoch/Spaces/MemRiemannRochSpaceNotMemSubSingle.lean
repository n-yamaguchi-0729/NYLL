/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalFinrankRiemannRochSpace
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions

/-! # A simple point imposes one condition on a nonnegative rational divisor -/

public section

namespace AlgebraicCurve

theorem exists_mem_riemannRochSpace_not_mem_sub_single_of_ringEquiv_ratFunc
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (e : RatFunc k ≃+* F) (he : ∀ c : k, e (algebraMap k (RatFunc k) c) = algebraMap k F c)
    (E : Divisor k F) (hE : 0 ≤ E.degree) (w : Place k F) :
    ∃ p ∈ riemannRochSpace E, p ∉ riemannRochSpace (E - Finsupp.single w 1) := by
  classical
  have := (rational_model e he).1
  let D : Divisor k F := E - Finsupp.single w 1
  obtain ⟨finite, small⟩ :=
    finiteDimensional_and_finrank_riemannRochSpace_of_ringEquiv_ratFunc e he D
  have large := (finiteDimensional_and_finrank_riemannRochSpace_of_ringEquiv_ratFunc e he E).2
  have deg : D.degree = E.degree - 1 := by
    rw [show D = E - Finsupp.single w 1 from rfl, map_sub, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  by_contra! h
  have sub : riemannRochSpace E ≤ riemannRochSpace D := fun p hp => h p hp
  have le := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective sub)
  omega

end AlgebraicCurve

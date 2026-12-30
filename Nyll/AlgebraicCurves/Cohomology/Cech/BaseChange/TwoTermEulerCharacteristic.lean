/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Euler characteristics of two-term complexes. -/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace CoherentBaseChange.TwoTermComplex

/-- The common image term cancels between the two dimension formulas. -/
private theorem index_formula {K : Type w} [Field K] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] (f : M →ₗ[K] N) :
    (Module.finrank K f.ker : ℤ) - Module.finrank K (N ⧸ f.range) =
      (Module.finrank K M : ℤ) - Module.finrank K N := by
  rw [← LinearMap.finrank_range_add_finrank_ker f,
    ← Submodule.finrank_quotient_add_finrank f.range, Nat.cast_add, Nat.cast_add,
    add_comm (Module.finrank K f.range : ℤ), add_sub_add_right_eq_sub]

theorem natCast_finrank_ker_baseChange_sub_natCast_finrank_quotient_range_eq_chi
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, v} R)
    (K : Type w) [Field K] [Algebra R K] :
    (Module.finrank K (LinearMap.ker (G.d.baseChange K)) : ℤ) -
      Module.finrank K ((K ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange K)) = G.chi := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  change _ = (Module.finrank R G.C0 : ℤ) - Module.finrank R G.C1
  simpa only [Module.finrank_baseChange] using index_formula (G.d.baseChange K)

end CoherentBaseChange.TwoTermComplex

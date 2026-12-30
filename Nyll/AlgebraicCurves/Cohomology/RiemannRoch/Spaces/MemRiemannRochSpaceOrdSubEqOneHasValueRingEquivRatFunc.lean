/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FinrankRiemannRochSpaceEqDegreeAddOne
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceOrdSubEqOneHasValueCurve

/-! # Interpolation on any rational model -/

public section

namespace AlgebraicCurve

theorem exists_mem_riemannRochSpace_ord_sub_eq_one_hasValue_of_ringEquiv_ratFunc
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (e : RatFunc k ≃+* F) (he : ∀ c : k, e (algebraMap k (RatFunc k) c) = algebraMap k F c)
    (U Zv Za : Finset (Place k F)) (t₀ : Place k F) (β : k)
    (val : Place k F → k) (bad : Finset k)
    (hUZv : Disjoint U Zv) (hUZa : Disjoint U Za) (hZ : Disjoint Zv Za)
    (ht₀U : t₀ ∉ U) (ht₀v : t₀ ∉ Zv) (ht₀a : t₀ ∉ Za)
    (hcard : Zv.card + 1 ≤ U.card) :
    ∃ g : F,
      g ∈ riemannRochSpace (∑ u ∈ U, Finsupp.single u (1 : ℤ)) ∧
      t₀.ord (g - algebraMap k F β) = 1 ∧
      (∀ z ∈ Zv, z.HasValue g (val z)) ∧
      (∀ z ∈ Za, ∃ γ : k, γ ∉ bad ∧ z.HasValue g γ) := by
  obtain ⟨curve, finite, zero⟩ := rational_model e he
  exact exists_mem_riemannRochSpace_ord_sub_eq_one_hasValue_of_degree_bound
    k F U Zv Za t₀ β val bad hUZv hUZa hZ ht₀U ht₀v ht₀a (by omega)

end AlgebraicCurve

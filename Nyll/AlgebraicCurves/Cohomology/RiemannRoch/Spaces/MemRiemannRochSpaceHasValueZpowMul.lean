/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceNotMemSubSingle
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceHasValueMul

/-! # Interpolation by prescribed leading coefficients

Removing all but one evaluation point leaves a divisor of nonnegative
degree. Its sections separate the last point by the genus-zero formula.
-/

public section

namespace AlgebraicCurve

open RationalFunctionField

theorem exists_mem_riemannRochSpace_forall_hasValue_zpow_mul_of_ringEquiv_ratFunc
    {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (e : RatFunc k ≃+* F) (he : ∀ c : k, e (algebraMap k (RatFunc k) c) = algebraMap k F c)
    {ι : Type*} [Fintype ι]
    (E : Divisor k F) (hE : (Fintype.card ι : ℤ) ≤ E.degree + 1)
    (a : ι → k) (ha : Function.Injective a) (c : ι → k) :
    ∃ p ∈ riemannRochSpace E, ∀ i,
      (Place.congrEquiv e he (RationalFunctionField.placeOfPoint k (a i))).HasValue
        (e (RatFunc.X - RatFunc.C (a i)) ^
            (E (Place.congrEquiv e he (RationalFunctionField.placeOfPoint k (a i)))) * p)
        (c i) := by
  classical
  have := (rational_model e he).1
  let v (i : ι) := Place.congrEquiv e he (placeOfPoint k (a i))
  let u (i : ι) := e (RatFunc.X - RatFunc.C (a i))
  have inj : Function.Injective v :=
    (Place.congrEquiv e he).injective.comp ((placeOfPoint_injective k).comp ha)
  refine exists_mem_riemannRochSpace_forall_hasValue_mul_of_exists_not_mem
    E v inj (fun i => u i ^ (E (v i))) ?_ ?_ c
  · intro i
    have order : (v i).ord (u i) = 1 := by
      change (Place.congrRingEquiv e he _).ord (e _) = _
      rw [Place.ord_congrRingEquiv]
      have val := ord_placeOfPoint_algebraMap (a i) (Polynomial.X_sub_C_ne_zero (a i))
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        Polynomial.rootMultiplicity_X_sub_C_self, Nat.cast_one] at val
      exact val
    have nz : u i ≠ 0 := fun h => zero_ne_one (by rw [h, Place.ord_zero] at order; exact order)
    exact ⟨zpow_ne_zero _ nz, by rw [Place.ord_zpow, order, mul_one]⟩
  · intro i
    let S := Finset.univ.erase i
    let D : Divisor k F := E - ∑ j ∈ S, Finsupp.single (v j) (1 : ℤ)
    have size : S.card + 1 = Fintype.card ι :=
      (Finset.card_erase_add_one (Finset.mem_univ i)).trans Finset.card_univ
    have nonneg : 0 ≤ D.degree := by
      unfold D
      rw [map_sub, map_sum]
      simp only [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
        mul_one, Finset.sum_const, nsmul_eq_mul]
      omega
    have split : E - ∑ j, Finsupp.single (v j) (1 : ℤ) = D - Finsupp.single (v i) 1 := by
      unfold D S
      rw [sub_sub, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [split]
    exact exists_mem_riemannRochSpace_not_mem_sub_single_of_ringEquiv_ratFunc e he D nonneg (v i)

end AlgebraicCurve

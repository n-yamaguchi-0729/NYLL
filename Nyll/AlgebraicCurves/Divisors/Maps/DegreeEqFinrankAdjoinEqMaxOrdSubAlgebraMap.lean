/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeEqFinrankAdjoinEqMaxNegOrd

/-! # Fibre degree by removing the principal part of a translated coordinate -/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_degree_eq_finrank_adjoin_of_eq_max_ord_sub_algebraMap
open AlgebraicCurve

namespace FibreDegE96

open AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem adicValuation_eq_exp (v : Place K F) {f : F} (hf : f ≠ 0) :
    v.adicValuation f = WithZero.exp (-v.ord f) :=
  v.adicValuation_eq_exp_neg_ord hf

theorem ord_sub_algebraMap_of_neg (v : Place K F) {x : F} (hx : x ≠ 0) (a : K) (_hxa : x -
  algebraMap K F a ≠ 0)
    (h : v.ord x < 0) : v.ord (x - algebraMap K F a) = v.ord x := by
  by_cases hz : algebraMap K F a = 0
  · rw [hz, sub_zero]
  rw [sub_eq_add_neg, ← map_neg]
  apply v.ord_add_eq_of_lt hx
  · rw [map_neg]
    exact neg_ne_zero.mpr hz
  · rw [v.ord_algebraMap]
    exact h

theorem ord_sub_algebraMap_nonneg (v : Place K F) {x : F} (hx : x ≠ 0) (a : K) (hxa : x -
  algebraMap K F a ≠ 0)
    (h : 0 ≤ v.ord x) : 0 ≤ v.ord (x - algebraMap K F a) :=
  (v.mem_iff_ord_nonneg hxa).mp (sub_mem (v.mem_of_ord_nonneg hx h) (v.algebraMap_mem' a))

end FibreDegE96

theorem _root_.AlgebraicCurve.Divisor.degree_eq_finrank_adjoin_of_eq_max_ord_sub_algebraMap
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (a : K) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (v.ord (x - algebraMap K F a))) :
    Divisor.degree D = (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) := by
  obtain ⟨P, coeff, _⟩ := HasPrincipalDivisors.existsUnique_orderDivisor
    (K := K) (x - algebraMap K F a)
  have hx0 : x ≠ 0 := fun eq => hx (by rw [eq]; exact isAlgebraic_zero)
  have ht : x - algebraMap K F a ≠ 0 :=
    sub_ne_zero.mpr (fun eq => hx (by rw [eq]; exact isAlgebraic_algebraMap a))
  have pole (v : Place K F) : (D - (P : Divisor K F)) v = max 0 (-v.ord x) := by
    rw [sub_apply, hD v, coeff v]
    rcases lt_or_ge (v.ord x) 0 with neg | pos
    · rw [FibreDegE96.ord_sub_algebraMap_of_neg v hx0 a ht neg,
        max_eq_left neg.le, zero_sub, max_eq_right (neg_nonneg.mpr neg.le)]
    · rw [max_eq_right (FibreDegE96.ord_sub_algebraMap_nonneg v hx0 a ht pos), sub_self,
        max_eq_left (neg_nonpos.mpr pos)]
  have degree := Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord x hx
    (D - (P : Divisor K F)) pole
  rw [map_sub, Divisor.mem_degZero.mp P.property, sub_zero] at degree
  exact degree

end AlgebraicCurves.Divisors.Proofs.Divisor_degree_eq_finrank_adjoin_of_eq_max_ord_sub_algebraMap
end ProofImplementation

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Norm.Transitivity
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.MonogenicIntegralClosure
import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqOneOrdEvalDerivativeEqZero

/-! # Kummer extensions at places where the radicand is a unit -/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ramificationIndexAlong_eq_one_of_pow_eq_of_mem_of_inv_mem

open _root_.Polynomial
open _root_.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace KummerUnram
open _root_.AlgebraicCurve

section Transport
variable {K : Type*} [Field K]

theorem valuation_eq_one_of_mem_of_not_mem_nonunits (A : ValuationSubring K) {x : K} (hx : x ∈ A)
  (hxn : x ∉ A.nonunits) :
    A.valuation x = 1 :=
  (A.valuation_eq_one_iff ⟨x, hx⟩).mp
    (IsLocalRing.notMem_maximalIdeal.mp fun h => hxn (A.coe_mem_nonunits_iff.mpr h))

end Transport

end AlgebraicCurve.KummerUnram

/-- A nonzero simple radical of an order-zero element is unramified over any
constant field in which the exponent is nonzero. -/
theorem _root_.AlgebraicCurve.Place.ramificationIndexAlong_eq_one_of_radical_unit
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (n : ℕ) (hn : (n : k) ≠ 0) (c : F') (zero : c ≠ 0)
    (gen : ∀ x : F', ∃ p : F[X], eval₂ φ.toRingHom c p = x)
    (u : F) (hu : φ u = c ^ n) (P : Place k F')
    (huP : (P.restrictAlong φ hφ).ord u = 0) :
    P.ramificationIndexAlong φ = 1 := by
  have pos : n ≠ 0 := fun e => hn (by rw [e, Nat.cast_zero])
  have scalar : (n : F') ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k F')).mpr hn
  have regular : P.ord c = 0 := by
    have power : P.ord (c ^ n) = 0 := by
      rw [← hu, P.ord_restrictAlong φ hφ, huP, mul_zero]
    rw [← zpow_natCast, P.ord_zpow] at power
    exact (mul_eq_zero.mp power).resolve_left (Int.natCast_ne_zero.mpr pos)
  have slope : eval₂ φ.toRingHom c (derivative (X ^ n - C u)) = (n : F') * c ^ (n - 1) := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval₂_mul, eval₂_C,
      map_natCast, eval₂_X_pow]
  apply Place.ramificationIndexAlong_eq_one_of_ord_eval_derivative_eq_zero φ hφ P c gen
    (X ^ n - C u) (monic_X_pow_sub_C u pos)
  · intro i
    apply (P.restrictAlong φ hφ).ord_nonneg_of_mem
    rw [coeff_sub, coeff_X_pow, coeff_C]
    apply sub_mem
    · split
      · exact one_mem _
      · exact zero_mem _
    · split
      · exact (P.restrictAlong φ hφ).integral_iff_order.mpr huP.ge
      · exact zero_mem _
  · rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.mpr hu.symm
  · rw [slope]
    exact mul_ne_zero scalar (pow_ne_zero _ zero)
  · rw [slope, P.ord_mul scalar (pow_ne_zero _ zero), P.ord_natCast, ← zpow_natCast,
      P.ord_zpow, regular, mul_zero, add_zero]

open AlgebraicCurve.KummerUnram in
theorem _root_.AlgebraicCurve.Place.ramificationIndexAlong_eq_one_of_pow_eq_of_mem_of_inv_mem
    {k F F' : Type*} [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (n : ℕ) (hn : (n : k) ≠ 0)
    (c : F') (hgen : Subfield.closure (Set.range φ ∪ {c}) = ⊤)
    (u : F) (hu : φ u = c ^ n)
    (P : AlgebraicCurve.Place k F')
    (huP : u ∈ (P.restrictAlong φ hφ).toValuationSubring ∧ u⁻¹ ∈ (P.restrictAlong φ
      hφ).toValuationSubring) :
    P.ramificationIndexAlong φ = 1 := by
  let : Algebra F F' := algebraAlong φ
  have gen : ∀ x : F', ∃ p : F[X], eval₂ φ.toRingHom c p = x := by
    have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
    have alg : IsIntegral F c := Algebra.IsIntegral.isIntegral c
    have field : IntermediateField.adjoin F {c} = ⊤ := by
      apply IntermediateField.toSubfield_injective
      rw [IntermediateField.adjoin_toSubfield]
      exact hgen
    have ring : Algebra.adjoin F {c} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alg.isAlgebraic,
        field, IntermediateField.top_toSubalgebra]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ring
    intro x
    have mem : x ∈ (aeval c : F[X] →ₐ[F] F').range := by rw [ring]; exact Algebra.mem_top
    exact mem
  -- The zero generator satisfies a linear equation even when the power equation is singular.
  by_cases zero : c = 0
  · apply Place.ramificationIndexAlong_eq_one_of_ord_eval_derivative_eq_zero φ hφ P c gen X monic_X
    · intro i
      rw [coeff_X]
      split
      · exact (Place.ord_one _).ge
      · exact (Place.ord_zero _).ge
    · rw [eval₂_X, zero]
    · rw [derivative_X, eval₂_one]
      exact one_ne_zero
    · rw [derivative_X, eval₂_one, Place.ord_one]
  exact Place.ramificationIndexAlong_eq_one_of_radical_unit φ hφ n hn c zero gen u hu P
    ((P.restrictAlong φ hφ).ord_eq_zero_of_mem_of_inv_mem huP.1 huP.2)

end AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_eq_one_of_pow_eq_of_mem_of_inv_mem
end ProofImplementation

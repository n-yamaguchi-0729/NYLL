/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.BivariateEvaluation
import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR

/-!
# Simple roots and divisibility of local parameters
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_sub_algebraMap_evalAt_eq_mul_of_derivative_evalEval_ne_zero

open _root_.AlgebraicCurve
open _root_.AlgebraicCurve.Place
open _root_.Polynomial
open _root_.IsLocalRing
open scoped Polynomial.Bivariate

/-- At a simple root the complementary factor remains a unit on the residue class. -/
private theorem simpleRootDivides {R : Type*} [CommRing R] [IsLocalRing R]
    (p : R[X]) {a b d : R} (root : p.eval a = 0) (simple : IsUnit (p.derivative.eval a))
    (close : b - a ∈ maximalIdeal R) (divides : d ∣ p.eval b) : d ∣ b - a := by
  obtain ⟨q, eq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from root)
  have unit : IsUnit (q.eval a) := by
    rw [eq, derivative_mul] at simple
    simpa using simple
  have same : residue R (q.eval b) = residue R (q.eval a) := by
    apply sub_eq_zero.mp
    rw [← map_sub, residue_eq_zero_iff]
    obtain ⟨c, hc⟩ : b - a ∣ q.eval b - q.eval a := sub_dvd_eval_sub _ _ _
    rw [hc]
    exact Ideal.mul_mem_right _ _ close
  have u : IsUnit (q.eval b) := by
    rw [← residue_ne_zero_iff_isUnit, same, residue_ne_zero_iff_isUnit]
    exact unit
  rw [eq, eval_mul, eval_sub, eval_X, eval_C] at divides
  have h := dvd_mul_of_dvd_left divides (↑(u.unit⁻¹) : R)
  rwa [mul_assoc, u.mul_val_inv, mul_one] at h

theorem
  _root_.AlgebraicCurve.Place.exists_sub_algebraMap_evalAt_eq_mul_of_derivative_evalEval_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {z y : F}
    (hz : z ∈ v.toValuationSubring) (hy : y ∈ v.toValuationSubring)
    (G : Polynomial (Polynomial K))
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (hsep : (Polynomial.derivative G).evalEval (v.evalAt z) (v.evalAt y) ≠ 0) :
    ∃ h ∈ v.toValuationSubring,
      y - algebraMap K F (v.evalAt y) = h * (z - algebraMap K F (v.evalAt z)) := by
  let Z : v.toValuationSubring := ⟨z, hz⟩
  let yVal : v.toValuationSubring := ⟨y, hy⟩
  let A := algebraMap K v.toValuationSubring
  let P := G.map (mapRingHom A)
  let a := A (v.evalAt z)
  let b := A (v.evalAt y)
  let p := P.map (evalRingHom a)
  have root : p.eval b = 0 := by
    have reduced : G.evalEval (v.evalAt z) (v.evalAt y) = 0 := by
      rw [← v.evalAt_evalEval hv G hz hy, hG]
      simpa using v.evalAt_algebraMap (0 : K)
    unfold p P a b A
    rw [map_evalRingHom_eval, map_mapRingHom_evalEval, reduced, map_zero]
  have simple : IsUnit (p.derivative.eval b) := by
    unfold p P a b A
    rw [derivative_map, map_evalRingHom_eval, derivative_map, map_mapRingHom_evalEval]
    exact (isUnit_iff_ne_zero.mpr hsep).map _
  have factor : Z - a ∣ p.eval yVal := by
    have zero : P.evalEval Z yVal = 0 := by
      rw [← ZeroMemClass.coe_eq_zero]
      unfold P A
      rw [coe_evalEval]
      exact hG
    unfold p
    rw [map_evalRingHom_eval, ← sub_zero (P.evalEval a yVal), ← zero]
    apply dvd_neg.mp
    rw [neg_sub]
    unfold Polynomial.evalEval
    exact sub_dvd_eval_sub _ _ _
  obtain ⟨c, hc⟩ := simpleRootDivides p root simple (v.sub_evalAt_mem_maximalIdeal hv hy) factor
  refine ⟨(c : F), c.property, ?_⟩
  rw [mul_comm]
  simpa [Z, yVal, a, b, A, v.coe_algebraMap] using
    congrArg (fun r : v.toValuationSubring => (r : F)) hc

end Place_exists_sub_algebraMap_evalAt_eq_mul_of_derivative_evalEval_ne_zero
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place

open Polynomial
open scoped Polynomial.Bivariate

theorem
ord_sub_algebraMap_evalAt_eq_one_of_derivative_evalEval_ne_zero_of_ord_sub_algebraMap_evalAt_eq_one
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {z y : F} (hz : z ∈ v.toValuationSubring)
    (G : Polynomial (Polynomial K))
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (hsep : (Polynomial.derivative G).evalEval (v.evalAt z) (v.evalAt y) ≠ 0)
    (hy1 : v.ord (y - algebraMap K F (v.evalAt y)) = 1) :
    v.ord (z - algebraMap K F (v.evalAt z)) = 1 := by
  have hy : y ∈ v.toValuationSubring := by
    have mem := v.mem_toValuationSubring_of_ord_nonneg (le_trans zero_le_one hy1.ge)
    simpa only [sub_add_cancel] using add_mem mem (v.algebraMap_mem' (v.evalAt y))
  obtain ⟨c, hc, e⟩ :=
    v.exists_sub_algebraMap_evalAt_eq_mul_of_derivative_evalEval_ne_zero hv hz hy G hG hsep
  rw [e] at hy1
  have nc : c ≠ 0 := by
    intro h
    simp only [h, zero_mul, v.ord_zero, zero_ne_one] at hy1
  have nz : z - algebraMap K F (v.evalAt z) ≠ 0 := by
    intro h
    rw [h, mul_zero, v.ord_zero] at hy1
    exact zero_ne_one hy1
  apply le_antisymm
  · rw [v.ord_mul nc nz] at hy1
    exact (le_add_of_nonneg_left (v.ord_nonneg_of_mem hc)).trans hy1.le
  · exact Int.add_one_le_of_lt ((v.mem_maximalIdeal_iff_ord_pos nz
      (sub_mem hz (v.algebraMap_mem' _))).mp (v.sub_evalAt_mem_maximalIdeal hv hz))

end AlgebraicCurve.Place
end ProofImplementation

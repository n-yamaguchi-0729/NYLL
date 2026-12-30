/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Norm.Defs
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksCore.RingTheory.NormTrace

/-! # Evaluating the norm of a shifted field generator -/

@[expose] public section

namespace AlgebraicCurve.Place

open Polynomial

theorem ord_norm_sub_eq_ord_eval {K F F' : Type*} [Field K] [Field F]
  [Field F'] [Algebra K F] [Algebra F F'] [Module.Finite F F'] (v : Place K F) (Q : Polynomial
  v.toValuationSubring) {x : F'} (hQ : Q.map (algebraMap v.toValuationSubring F) = minpoly F x)
  (hdeg : (minpoly F x).natDegree = Module.finrank F F') (b : v.toValuationSubring) : v.ord
  (Algebra.norm F (x - algebraMap F F' (b : F))) =
    v.ord ((Q.eval b : v.toValuationSubring) : F) := by
  let E := IntermediateField.adjoin F ({x} : Set F')
  have hE := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  have hdim : Module.finrank F E = Module.finrank F F' :=
    (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)).trans hdeg
  have hindex : Module.finrank E F' = 1 := by
    have h := Module.finrank_mul_finrank F E F'
    rw [hdim] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (mul_one _).symm)
  have : Module.Free (Algebra.adjoin F ({x} : Set F')) F' := by
    rw [← hE]
    change Module.Free E F'
    infer_instance
  have hchar : (LinearMap.mul F F' x).charpoly = minpoly F x := by
    rw [charPoly_mul_eq_minpoly_pow, ← hE]
    change (minpoly F x) ^ Module.finrank E F' = minpoly F x
    rw [hindex, pow_one]
  have hvalue : (minpoly F x).eval (b : F) = (Q.eval b : v.toValuationSubring) := by
    rw [← hQ, eval_map]
    exact eval₂_at_apply (algebraMap v.toValuationSubring F) b
  have hdet := (LinearMap.mul F F' x).eval_charpoly (b : F)
  rw [hchar, hvalue] at hdet
  have hmul : Algebra.lmul F F' (x - algebraMap F F' (b : F)) =
      (-1 : F) • (algebraMap F (Module.End F F') (b : F) - LinearMap.mul F F' x) := by
    ext y
    simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.smul_apply,
      LinearMap.sub_apply, Module.algebraMap_end_apply, neg_one_smul, neg_sub]
    rw [Algebra.smul_def, sub_mul]
  rw [Algebra.norm_apply, hmul, LinearMap.det_smul, ← hdet]
  rcases eq_or_ne (↑(Q.eval b) : F) 0 with h | h
  · rw [h, mul_zero]
  · rw [v.ord_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h,
      ← zpow_natCast, v.ord_zpow, v.ord_neg, v.ord_one, mul_zero, zero_add]

end AlgebraicCurve.Place

namespace AlgebraicCurves.Places.Proofs.Place_ord_norm_sub_eq_ord_eval.S09NR

/-- Compatibility name for the original exported norm-order theorem. -/
alias ord_norm_sub_eq := AlgebraicCurve.Place.ord_norm_sub_eq_ord_eval

end AlgebraicCurves.Places.Proofs.Place_ord_norm_sub_eq_ord_eval.S09NR

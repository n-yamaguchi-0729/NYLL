/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.BivariateEvaluation

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # A bivariate relation with unit leading coefficient gives integrality at a place -/

@[expose] public section

namespace AlgebraicCurve.Place

open Polynomial IsLocalRing
open scoped Polynomial.Bivariate

/-- A root is regular at a rational place if the specialized leading coefficient has
nonzero residue there. -/
theorem mem_toValuationSubring_of_evalEval_eq_zero_of_eval_leadingCoeff_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {z y : F} (hz : z ∈ v.toValuationSubring)
    (G : Polynomial (Polynomial K))
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (hlead : G.leadingCoeff.eval (v.evalAt z) ≠ 0) :
    y ∈ v.toValuationSubring := by
  let O := v.toValuationSubring
  let e : K[X] →+* O := eval₂RingHom (algebraMap K O) ⟨z, hz⟩
  let q : O[X] := G.map e
  have hcoeff (p : K[X]) : (e p : F) = eval₂ (algebraMap K F) z p := by
    change (algebraMap O F) (eval₂ (algebraMap K O) ⟨z, hz⟩ p) = _
    rw [hom_eval₂, ← IsScalarTower.algebraMap_eq K O F]
    rfl
  have hunit : IsUnit (e G.leadingCoeff) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [v.residue_eq_algebraMap_evalAt hv, hcoeff, ← eval_map, v.evalAt_eval hv _ hz]
    exact (map_ne_zero (algebraMap K v.ResidueField)).mpr hlead
  have hqunit : IsUnit q.leadingCoeff := by
    change IsUnit (G.map e).leadingCoeff
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero e hunit.ne_zero]
    exact hunit
  have hroot : q.eval₂ (algebraMap O F) y = 0 := by
    have hcomp : (algebraMap O F).comp e = eval₂RingHom (algebraMap K F) z :=
      RingHom.ext hcoeff
    change eval₂ (algebraMap O F) y (G.map e) = 0
    rw [eval₂_map, hcomp, eval₂_eval₂RingHom_apply]
    exact hG
  obtain ⟨a, ha⟩ := hqunit
  have hnorm : (↑a⁻¹ : O) * q.leadingCoeff = 1 := ha ▸ Units.inv_mul a
  have hint : IsIntegral O y := by
    refine ⟨C (↑a⁻¹ : O) * q, monic_C_mul_of_mul_leadingCoeff_eq_one hnorm, ?_⟩
    change eval₂ (algebraMap O F) y (C (↑a⁻¹ : O) * q) = 0
    rw [eval₂_mul, hroot, mul_zero]
  exact LocalSubring.mem_of_isMax_of_isIntegral O.isMax_toLocalSubring hint

end AlgebraicCurve.Place

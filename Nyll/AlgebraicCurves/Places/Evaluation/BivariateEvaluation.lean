/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Polynomial evaluation at a rational place -/

@[expose] public section

namespace AlgebraicCurve.Place

open Polynomial
open scoped Polynomial.Bivariate

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

private theorem regularEvaluation_constants (hv : v.IsRational) :
    (v.regularEvaluation hv).comp (algebraMap K v.toValuationSubring) = RingHom.id K := by
  apply RingHom.ext
  intro c
  exact v.evalAt_algebraMap c

theorem coe_evalEval (P : K[X][Y]) (a b : v.toValuationSubring) :
    (((P.map (mapRingHom (algebraMap K v.toValuationSubring))).evalEval a b :
      v.toValuationSubring) : F) =
      (P.map (mapRingHom (algebraMap K F))).evalEval (a : F) (b : F) := by
  change algebraMap v.toValuationSubring F
    ((P.map (mapRingHom (algebraMap K v.toValuationSubring))).evalEval a b) = _
  rewrite [← map_mapRingHom_evalEval (algebraMap v.toValuationSubring F),
    Polynomial.map_map, mapRingHom_comp, ← IsScalarTower.algebraMap_eq]
  rfl

private theorem coe_eval (p : K[X]) (a : v.toValuationSubring) :
    (((p.map (algebraMap K v.toValuationSubring)).eval a : v.toValuationSubring) : F) =
      (p.map (algebraMap K F)).eval (a : F) := by
  change algebraMap v.toValuationSubring F ((p.map (algebraMap K v.toValuationSubring)).eval a) = _
  rewrite [eval_map, hom_eval₂, ← IsScalarTower.algebraMap_eq, eval_map]
  rfl

theorem eval_mem (p : K[X]) {z : F} (hz : z ∈ v.toValuationSubring) :
    (p.map (algebraMap K F)).eval z ∈ v.toValuationSubring := by
  rw [← v.coe_eval p ⟨z, hz⟩]
  exact SetLike.coe_mem _

theorem evalAt_evalEval (hv : v.IsRational) (P : K[X][Y]) {z y : F}
    (hz : z ∈ v.toValuationSubring) (hy : y ∈ v.toValuationSubring) :
    v.evalAt ((P.map (mapRingHom (algebraMap K F))).evalEval z y) =
      P.evalEval (v.evalAt z) (v.evalAt y) := by
  let a : v.toValuationSubring := ⟨z, hz⟩
  let b : v.toValuationSubring := ⟨y, hy⟩
  have identity : mapRingHom (RingHom.id K) = RingHom.id K[X] := by
    apply RingHom.ext
    intro p
    change p.map (RingHom.id K) = p
    rw [Polynomial.map_id]
  rw [← v.coe_evalEval P a b]
  change v.regularEvaluation hv
    ((P.map (mapRingHom (algebraMap K v.toValuationSubring))).evalEval a b) =
    P.evalEval (v.regularEvaluation hv a) (v.regularEvaluation hv b)
  rw [← map_mapRingHom_evalEval (v.regularEvaluation hv), Polynomial.map_map,
    mapRingHom_comp, v.regularEvaluation_constants hv, identity, Polynomial.map_id]

theorem evalAt_eval (hv : v.IsRational) (p : K[X]) {z : F} (hz : z ∈ v.toValuationSubring) :
    v.evalAt ((p.map (algebraMap K F)).eval z) = p.eval (v.evalAt z) := by
  let a : v.toValuationSubring := ⟨z, hz⟩
  rw [← v.coe_eval p a]
  change v.regularEvaluation hv ((p.map (algebraMap K v.toValuationSubring)).eval a) =
    p.eval (v.regularEvaluation hv a)
  rw [eval_map, hom_eval₂, v.regularEvaluation_constants hv, ← eval_map, Polynomial.map_id]

end AlgebraicCurve.Place

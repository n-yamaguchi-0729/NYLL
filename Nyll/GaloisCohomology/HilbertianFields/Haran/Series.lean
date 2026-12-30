/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The formal parameter centered at a rational specialization

This choice of parameter allows an unramified specialization to be
lifted to series over a finite extension of the constants.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

noncomputable section

variable {K : Type*} [Field K] (a : K) (L : Type*) [Field L] [Algebra K L]

/-- The series parameter centered at `a`. -/
def parameter (a : K) (L : Type*) [Field L] [Algebra K L] : PowerSeries L :=
  PowerSeries.X + algebraMap K (PowerSeries L) a

/-- The same parameter viewed in the fraction field. -/
def fractionParameter : FractionRing (PowerSeries L) :=
  algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) (parameter a L)

/-- Substitution of the lifted parameter into polynomials. -/
def parameterMap : K[X] →+* FractionRing (PowerSeries L) :=
  (aeval (fractionParameter a L) : K[X] →ₐ[K] FractionRing (PowerSeries L)).toRingHom

/-- Reduction of the series parameter recovers the given specialization. -/
@[simp] theorem constantCoeff_parameter :
    PowerSeries.constantCoeff (parameter a L) = algebraMap K L a := by
  rw [parameter, map_add, PowerSeries.constantCoeff_X, zero_add]
  exact PowerSeries.constantCoeff_C _

/-- Substitution commutes with the embedding into the fraction field. -/
theorem parameterMap_eq : parameterMap a L =
    (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).comp
      (aeval (parameter a L) : K[X] →ₐ[K] PowerSeries L).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [parameterMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_C, ← IsScalarTower.algebraMap_apply]
  · simp only [parameterMap, fractionParameter, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, RingHom.coe_comp, Function.comp_apply]

end

end HilbertianFields.Haran

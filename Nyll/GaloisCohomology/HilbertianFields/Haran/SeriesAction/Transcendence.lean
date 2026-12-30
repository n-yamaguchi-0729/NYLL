/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Series
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Transcendence of the centered formal parameter

The indeterminate is nonzero and is not a unit in the power series ring.
This excludes algebraicity over the coefficient field. Translation by the
center and passage to fractions preserve this property.
-/

@[expose] public section

namespace HilbertianFields.Haran

variable {K : Type*} [Field K] (a : K) (L : Type*) [Field L] [Algebra K L]

/-- The centered parameter remains transcendental over the extended coefficient field. -/
theorem transcendental_fractionParameter : Transcendental L (fractionParameter a L) := by
  have hX : Transcendental L (PowerSeries.X : PowerSeries L) := by
    apply Transcendental.of_not_isUnit PowerSeries.X_ne_zero
    intro hu
    have h := hu.map PowerSeries.constantCoeff
    rw [PowerSeries.constantCoeff_X] at h
    exact h.ne_zero rfl
  rw [fractionParameter, transcendental_algebraMap_iff (IsFractionRing.injective _ _),
    parameter, IsScalarTower.algebraMap_apply K L]
  intro h
  apply hX
  simpa only [add_sub_cancel_right] using h.sub (isAlgebraic_algebraMap (algebraMap K L a))

/-- The centered parameter is transcendental over the base field. -/
theorem transcendental_fractionParameter_of_base :
    Transcendental K (fractionParameter a L) :=
  (transcendental_fractionParameter a L).of_tower_top K

/-- Substitution of the centered formal parameter is injective on polynomials. -/
theorem parameterMap_injective : Function.Injective (parameterMap a L) :=
  transcendental_iff_injective.mp (transcendental_fractionParameter_of_base a L)

end HilbertianFields.Haran

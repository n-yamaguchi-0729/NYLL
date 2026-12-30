/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Series

/-!
# Linear projection of formal power series

Apply a linear functional on an extension of fields to each coefficient.
The resulting operation is linear over the ground power series ring.
-/

@[expose] public section

namespace HilbertianFields.Haran

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (φ : L →ₗ[K] K)

/-- Apply a functional on the constants coefficient by coefficient. -/
noncomputable def seriesProjection : PowerSeries L →ₗ[PowerSeries K] PowerSeries K where
  toFun u := PowerSeries.mk fun n ↦ φ (PowerSeries.coeff n u)
  map_add' u v := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_add]
  map_smul' s u := by
    apply PowerSeries.ext
    intro n
    rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_apply'']
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_map, map_sum,
      ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Projection acts on constants by the given functional. -/
theorem seriesProjection_C (c : L) :
    seriesProjection φ (PowerSeries.C c) = PowerSeries.C (φ c) := by
  apply PowerSeries.ext
  intro n
  simp only [seriesProjection, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_C, apply_ite φ, map_zero]

/-- A factor from the base power series ring passes through the projection. -/
theorem seriesProjection_mul_map (u : PowerSeries L) (t : PowerSeries K) :
    seriesProjection φ (u * PowerSeries.map (algebraMap K L) t) = seriesProjection φ u * t := by
  rw [mul_comm u, ← PowerSeries.algebraMap_apply'', ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

/-- A functional preserving one retracts the embedding of power series. -/
theorem seriesProjection_map (hφ : φ 1 = 1) (t : PowerSeries K) :
    seriesProjection φ (PowerSeries.map (algebraMap K L) t) = t := by
  have h : seriesProjection φ 1 = 1 := by
    simpa only [map_one, hφ] using seriesProjection_C φ 1
  rw [← one_mul (PowerSeries.map _ _), seriesProjection_mul_map, h, one_mul]

end HilbertianFields.Haran

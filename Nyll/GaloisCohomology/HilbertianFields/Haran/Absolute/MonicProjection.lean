/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Absolute.SeriesProjection
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Projecting polynomial equations at power series

For a monic equation over an extension of the constants, project the
coefficients using a functional preserving one. A power series solution
defined over the ground field still solves the projected equation.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem exists_projected_aeval (φ : L →ₗ[K] K) (p : L[X]) :
    ∃ r : K[X], ∀ t : PowerSeries K, aeval t r =
      seriesProjection φ (aeval (PowerSeries.map (algebraMap K L) t) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, fun t ↦ ?_⟩
    rw [map_add, map_add, map_add, hr, hs]
  | monomial n c =>
    refine ⟨monomial n (φ c), fun t ↦ ?_⟩
    rw [aeval_monomial, aeval_monomial, ← map_pow, seriesProjection_mul_map,
      PowerSeries.algebraMap_eq, PowerSeries.algebraMap_eq, seriesProjection_C]

/-- Project a monic equation for a power series to the ground polynomial
ring while preserving its degree in the second variable. -/
theorem exists_monic_equation_of_seriesMap_root {t b : PowerSeries K} {q : L[X][X]}
    (hq : q.Monic) (hb : eval₂ (aeval (PowerSeries.map (algebraMap K L) t)).toRingHom
      (PowerSeries.map (algebraMap K L) b) q = 0) :
    ∃ p : K[X][X], p.Monic ∧ p.natDegree = q.natDegree ∧
      eval₂ (aeval t).toRingHom b p = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  choose a ha using fun i ↦ exists_projected_aeval φ (q.coeff i)
  let r := ∑ i ∈ Finset.range q.natDegree, C (a i) * X ^ i
  have hdeg : r.degree < q.natDegree := by
    unfold r
    rw [← Fin.sum_univ_eq_sum_range]
    exact degree_sum_fin_lt (fun i ↦ a i)
  refine ⟨X ^ q.natDegree + r, monic_X_pow_add hdeg, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg), natDegree_X_pow]
  · have hp := congrArg (seriesProjection φ) hb
    rw [hq.as_sum, map_zero] at hp
    unfold r
    simpa only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, ← map_pow,
      seriesProjection_map φ hφ, seriesProjection_mul_map, ha] using hp

/-- Changing constants commutes with simultaneous substitution of two
power series in a bivariate polynomial. -/
theorem eval₂_seriesMap_map (L : Type*) [Field L] [Algebra K L]
    (g : K[X][X]) (t b : PowerSeries K) :
    eval₂ (aeval (PowerSeries.map (algebraMap K L) t)).toRingHom
      (PowerSeries.map (algebraMap K L) b) (g.map (mapRingHom (algebraMap K L))) =
      PowerSeries.map (algebraMap K L) (eval₂ (aeval t).toRingHom b g) := by
  let j := PowerSeries.map (algebraMap K L)
  have hc : (algebraMap L (PowerSeries L)).comp (algebraMap K L) =
      j.comp (algebraMap K (PowerSeries K)) := by
    exact RingHom.ext fun c ↦ (PowerSeries.map_C (algebraMap K L) c).symm
  have he : (aeval (j t) (R := L)).toRingHom.comp (mapRingHom (algebraMap K L)) =
      j.comp (aeval t (R := K)).toRingHom := by
    exact RingHom.ext fun p ↦ (map_aeval_eq_aeval_map hc p t).symm
  rw [eval₂_map, he]
  exact (Polynomial.hom_eval₂ g _ j b).symm

end HilbertianFields.Haran

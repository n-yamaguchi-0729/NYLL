/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.SeriesAction.Coefficients
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Descent of fractions of formal power series

Over a field every denominator is a unit times a power of the formal
variable. Clearing that power reduces Galois descent of fractions to
descent of each coefficient. The argument works in any characteristic.
-/

@[expose] public section

namespace HilbertianFields.Haran

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every fraction of power series becomes an integral series after
multiplication by some power of the variable. -/
theorem exists_mul_pow_X_eq_series (z : FractionRing (PowerSeries L)) :
    ∃ (n : ℕ) (s : PowerSeries L),
      z * (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) PowerSeries.X) ^ n =
        algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) s := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (PowerSeries L) z
  have hy0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_divided_by_X_pow_order hy0
  have he : (PowerSeries.X : PowerSeries L) ^ y.order.toNat * ↑u = y := by
    rw [hu, PowerSeries.X_pow_order_mul_divXPowOrder]
  have hy' : algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hy0
  refine ⟨y.order.toNat, x * ↑(u⁻¹), ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hy', ← map_pow, ← map_mul, ← map_mul]
  conv_rhs => rw [← he]
  rw [mul_mul_mul_comm x (↑(u⁻¹) : PowerSeries L), Units.inv_mul, mul_one]

/-- Coefficient extension lands in the fixed field of the coefficientwise action. -/
theorem seriesAction_seriesExtension (σ : Gal(L/K)) (z : FractionRing (PowerSeries K)) :
    seriesAction K L σ (seriesExtension K L z) = seriesExtension K L z := by
  have hs (s : PowerSeries K) :
      PowerSeries.map σ.toRingEquiv.toRingHom (PowerSeries.map (algebraMap K L) s) =
        PowerSeries.map (algebraMap K L) s := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact σ.commutes _
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (PowerSeries K) z
  rw [map_div₀, map_div₀, seriesExtension_algebraMap, seriesExtension_algebraMap,
    seriesAction_powerSeries, seriesAction_powerSeries, hs, hs]

variable [FiniteDimensional K L] [IsGalois K L]

private theorem exists_coefficients_of_fixed (s : PowerSeries L)
    (h : ∀ σ : Gal(L/K), PowerSeries.map σ.toRingEquiv.toRingHom s = s) :
    ∃ s₀ : PowerSeries K, PowerSeries.map (algebraMap K L) s₀ = s := by
  have hb (n : ℕ) : ∃ c : K, algebraMap K L c = PowerSeries.coeff n s := by
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro σ
    exact congrArg (PowerSeries.coeff n) (h σ)
  choose c hc using hb
  refine ⟨PowerSeries.mk c, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hc]

/-- A fraction of power series over a finite Galois extension descends to
the base field if it is fixed under the coefficientwise action. -/
theorem exists_seriesExtension_of_fixed (z : FractionRing (PowerSeries L))
    (h : ∀ σ : Gal(L/K), seriesAction K L σ z = z) :
    ∃ z₀ : FractionRing (PowerSeries K), seriesExtension K L z₀ = z := by
  obtain ⟨n, s, hs⟩ := exists_mul_pow_X_eq_series z
  have hs' (σ : Gal(L/K)) : PowerSeries.map σ.toRingEquiv.toRingHom s = s := by
    apply IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))
    rw [← seriesAction_powerSeries σ, ← hs, map_mul, h, map_pow, seriesAction_powerSeries,
      PowerSeries.map_X]
  obtain ⟨s₀, he⟩ := exists_coefficients_of_fixed s hs'
  have hX : algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  refine ⟨algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) s₀ /
    (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) PowerSeries.X) ^ n, ?_⟩
  rw [map_div₀, map_pow, seriesExtension_algebraMap, seriesExtension_algebraMap,
    PowerSeries.map_X, he, div_eq_iff (pow_ne_zero n hX), hs]

end HilbertianFields.Haran

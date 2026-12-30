/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Series

/-!
# Extending coefficients in the field of power series fractions

Coefficient field embeddings act on power series and hence on their
fraction fields. The action fixes the formal variable and respects the
choice of a parameter centered at a point of the base field.
-/

@[expose] public section

namespace HilbertianFields.Haran

noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Extension of the coefficients from `K` to `L` on the fraction fields of
the formal power series rings. -/
def seriesExtension :
    FractionRing (PowerSeries K) →ₐ[K] FractionRing (PowerSeries L) :=
  let f := (IsScalarTower.toAlgHom K (PowerSeries L) (FractionRing (PowerSeries L))).comp
    (PowerSeries.mapAlgHom (Algebra.ofId K L))
  IsFractionRing.liftAlgHom (g := f)
    ((IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))).comp
      (PowerSeries.map_injective _ (algebraMap K L).injective))

/-- On integral power series this extension maps the coefficients term by term. -/
theorem seriesExtension_algebraMap (s : PowerSeries K) :
    seriesExtension K L (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) s) =
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
        (PowerSeries.map (algebraMap K L) s) := by
  exact IsFractionRing.lift_algebraMap (K := FractionRing (PowerSeries K))
    (g := (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))).comp
      (PowerSeries.map (algebraMap K L)))
    ((IsFractionRing.injective (PowerSeries L) (FractionRing (PowerSeries L))).comp
      (PowerSeries.map_injective _ (algebraMap K L).injective)) s

/-- On constant series the fraction-field embedding is the given extension. -/
theorem seriesExtension_algebraMap_const (b : K) :
    seriesExtension K L (algebraMap K (FractionRing (PowerSeries K)) b) =
      algebraMap L (FractionRing (PowerSeries L)) (algebraMap K L b) := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- Coefficient automorphisms act on power series. -/
def powerSeriesAction : Gal(L/K) →* (PowerSeries L ≃ₐ[K] PowerSeries L) where
  toFun σ := AlgEquiv.ofBijective (PowerSeries.mapAlgHom σ.toAlgHom)
    ⟨PowerSeries.map_injective _ σ.injective, PowerSeries.map_surjective _ σ.surjective⟩
  map_one' := by
    apply AlgEquiv.ext
    intro s
    rfl
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro s
    rfl

/-- The coefficientwise Galois action on the field of power series fractions. -/
def seriesAction : Gal(L/K) →* Gal(FractionRing (PowerSeries L)/K) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom (A := K) (B := PowerSeries L)
    K (FractionRing (PowerSeries L))).comp (powerSeriesAction K L)

variable {K L}

/-- The action on the fraction field restricts to coefficientwise action
on the ring of formal power series. -/
theorem seriesAction_powerSeries (σ : Gal(L/K)) (s : PowerSeries L) :
    seriesAction K L σ (algebraMap (PowerSeries L) (FractionRing (PowerSeries L)) s) =
      algebraMap (PowerSeries L) (FractionRing (PowerSeries L))
        (PowerSeries.map σ.toRingEquiv.toRingHom s) :=
  IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K _ _ (powerSeriesAction K L σ) s

/-- On constants, the action restricts to the original field automorphism. -/
theorem seriesAction_algebraMap (σ : Gal(L/K)) (b : L) :
    seriesAction K L σ (algebraMap L (FractionRing (PowerSeries L)) b) =
      algebraMap L (FractionRing (PowerSeries L)) (σ b) := by
  rw [IsScalarTower.algebraMap_apply L (PowerSeries L),
    IsScalarTower.algebraMap_apply L (PowerSeries L) _ (σ b),
    seriesAction_powerSeries, PowerSeries.algebraMap_apply, PowerSeries.map_C]
  rfl

/-- The centered parameter is fixed under all coefficient automorphisms. -/
theorem seriesAction_fractionParameter (σ : Gal(L/K)) (a : K) :
    seriesAction K L σ (fractionParameter a L) = fractionParameter a L := by
  rw [fractionParameter, seriesAction_powerSeries, parameter, map_add, PowerSeries.map_X,
    PowerSeries.algebraMap_apply, PowerSeries.map_C]
  change algebraMap _ _ (PowerSeries.X + PowerSeries.C (σ (algebraMap K L a))) = _
  rw [σ.commutes]

/-- The centered parameter over the extension field is obtained by
extending the coefficients of the centered parameter over the base. -/
theorem seriesExtension_fractionParameter (a : K) (L : Type*) [Field L] [Algebra K L] :
    seriesExtension K L (fractionParameter a K) = fractionParameter a L := by
  rw [fractionParameter, fractionParameter, seriesExtension_algebraMap, parameter, parameter,
    map_add, PowerSeries.map_X, PowerSeries.algebraMap_apply, PowerSeries.map_C,
    PowerSeries.algebraMap_apply]
  rfl

end

end HilbertianFields.Haran

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Absolute.Irreducible
public import Nyll.GaloisCohomology.HilbertianFields.Haran.SeriesAction.Descent
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.IntegralGenerator

/-!
# A regular generator after a finite extension of constants

The Galois action on coefficients fixes one generator of the splitting
field over the extended rational function field. Its formal branch is
defined over the ground field, so its equation is absolutely irreducible.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Changing the constant field commutes with evaluating the parameter. -/
theorem aeval_comp_mapRingHom {A : Type*} [Field A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] (x : A) :
    (aeval x : L[X] →ₐ[L] A).toRingHom.comp (mapRingHom (algebraMap K L)) =
      (aeval x : K[X] →ₐ[K] A).toRingHom :=
  RingHom.ext fun p => aeval_map_algebraMap L x p

/-- Descent of an equation from a constant extension of the field of
formal series. -/
theorem eval₂_parameterMap_eq_zero_of_extension (L : Type*) [Field L] [Algebra K L]
    {a : K} {z : FractionRing (PowerSeries K)} {g : K[X][X]}
    (h : eval₂ (parameterMap a L) (seriesExtension K L z) g = 0) :
    eval₂ (parameterMap a K) z g = 0 := by
  let i := (seriesExtension K L).toRingHom
  have he : i.comp (parameterMap a K) = parameterMap a L := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [i, parameterMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C, AlgHom.commutes]
    · simp only [i, parameterMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, seriesExtension_fractionParameter]
  apply i.injective
  rw [hom_eval₂, he, map_zero]
  exact h

variable [FiniteDimensional K L] [IsGalois K L]

/-- One generator defined over the original field of constants realizes
a splitting field after extension of the constants. The defining equation
is irreducible over both the enlarged and the algebraically closed constants. -/
theorem exists_regular_generator {p : K[X][X]}
    (hsep : (p.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (a : K) (hs : (p.map (parameterMap a L)).Splits) :
    let x := fractionParameter a L
    ∃ (g : K[X][X]) (z : FractionRing (PowerSeries L)),
      g.Monic ∧ Irreducible (g.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      Irreducible (g.map (mapRingHom (algebraMap K L))) ∧
      eval₂ (parameterMap a L) z g = 0 ∧
      IsSplittingField L⟮x⟯ L⟮x⟯⟮z⟯
        (p.map (aeval (⟨x, mem_adjoin_simple_self L x⟩ : L⟮x⟯) : K[X] →ₐ[K] L⟮x⟯).toRingHom) ∧
      IsGalois L⟮x⟯ L⟮x⟯⟮z⟯ := by
  obtain ⟨z, hz, ⟨g, hm, hi, hg⟩, hsplit, hgal⟩ :=
    exists_integral_invariant_generator (seriesAction K L) seriesAction_algebraMap
      (transcendental_fractionParameter_of_base a L)
      (fun σ => seriesAction_fractionParameter σ a) hsep hs
  obtain ⟨y, rfl⟩ := exists_seriesExtension_of_fixed z hz
  have he := eval₂_parameterMap_eq_zero_of_extension L (a := a) hg
  exact ⟨g, _, hm, irreducible_map_of_series_root (AlgebraicClosure K) a hm hi he,
    irreducible_map_of_series_root L a hm hi he, hg, hsplit, hgal⟩

end HilbertianFields.Haran

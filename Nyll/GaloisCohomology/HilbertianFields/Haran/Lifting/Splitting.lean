/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Series
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Lifting.GoodReduction
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Lifting.Hensel
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Splitting over power series with finite Galois constants

For a monic generically separable polynomial, choose a separable fiber.
Its splitting field supplies the constants for Hensel lifting after any
power series substitution centered at that fiber.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

universe u v

variable {K : Type u} [Field K] {p : K[X][X]} {a : K}
variable {L : Type v} [Field L] [Algebra K L]

/-- Reduction of a power series substitution amounts to specialization at
the constant coefficient, followed by scalar extension. -/
theorem map_constantCoeff_aeval (p : K[X][X]) {t : PowerSeries L}
    (ht : PowerSeries.constantCoeff t = algebraMap K L a) :
    (p.map (aeval t).toRingHom).map PowerSeries.constantCoeff =
      (p.map (evalRingHom a)).map (algebraMap K L) := by
  rw [map_map, map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_C, coe_evalRingHom, eval_C]
    exact PowerSeries.constantCoeff_C _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X, coe_evalRingHom, eval_X, ht]

/-- If a monic polynomial has separable reduction at a rational point and
the reduction splits over `L`, any power series substitution centered at
that point splits over the power series ring with coefficients in `L`. -/
theorem splits_aeval_of_specialization (hm : p.Monic)
    (hs : (p.map (evalRingHom a)).Separable)
    (hsp : ((p.map (evalRingHom a)).map (algebraMap K L)).Splits)
    {t : PowerSeries L} (ht : PowerSeries.constantCoeff t = algebraMap K L a) :
    (p.map (aeval t).toRingHom).Splits := by
  apply splits_of_separable_constantCoeff (hm.map _)
  · rw [map_constantCoeff_aeval p ht]
    exact hs.map
  · rw [map_constantCoeff_aeval p ht]
    exact hsp

/-- Lifting a split separable fiber to the translated power series parameter
and extending to the fraction field preserves splitting. -/
theorem splits_parameterMap_of_specialization (hm : p.Monic)
    (hs : (p.map (evalRingHom a)).Separable)
    (hsp : ((p.map (evalRingHom a)).map (algebraMap K L)).Splits) :
    (p.map (parameterMap a L)).Splits := by
  rw [parameterMap_eq, ← map_map]
  exact (splits_aeval_of_specialization hm hs hsp (constantCoeff_parameter a L)).map _

/-- A monic generically separable polynomial splits after translating the
parameter and passing to a power series fraction field over a finite Galois
extension of constants, as in Haran's Hilbertian criterion. -/
theorem exists_splitting_parameterMap [Infinite K] (hm : p.Monic)
    (hs : (p.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    ∃ (a : K) (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L), (p.map (parameterMap a L)).Splits := by
  obtain ⟨a, ha⟩ := exists_separable_specialization hm hs
  let q := p.map (evalRingHom a)
  refine ⟨a, q.SplittingField, inferInstance, inferInstance, inferInstance,
    IsGalois.of_separable_splitting_field ha, ?_⟩
  exact splits_parameterMap_of_specialization hm ha (SplittingField.splits q)

end HilbertianFields.Haran

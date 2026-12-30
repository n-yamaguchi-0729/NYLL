/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Absolute.MonicProjection
public import Nyll.GaloisCohomology.HilbertianFields.Haran.SeriesAction.Transcendence
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.CommonRoot
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Absolute irreducibility from a formal branch

A root of a monic equation in the fraction field of the power series
ring belongs to the ring itself. If the equation factors over a larger
constant field, a factor vanishing at the same root descends to an
equation over the ground field of the same degree. Irreducibility over
the original constants then forces that factor to have full degree.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

variable {K : Type*} [Field K]

/-- A formal Laurent series solving a monic polynomial equation with
coefficients regular in the centered parameter has no pole. -/
theorem exists_powerSeries_of_monic_root (a : K) {g : K[X][X]} (hm : g.Monic)
    {z : FractionRing (PowerSeries K)} (hz : eval₂ (parameterMap a K) z g = 0) :
    ∃ b : PowerSeries K, algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) b = z := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨g.map (aeval (parameter a K)).toRingHom, hm.map _, ?_⟩
  rw [eval₂_map, ← parameterMap_eq]
  exact hz

/-- An irreducible monic equation with a ground-field formal branch at a
rational point stays irreducible under every extension of constants. -/
theorem irreducible_map_of_series_root (L : Type*) [Field L] [Algebra K L] (a : K)
    {g : K[X][X]} (hm : g.Monic) (hi : Irreducible g)
    {z : FractionRing (PowerSeries K)} (hz : eval₂ (parameterMap a K) z g = 0) :
    Irreducible (g.map (mapRingHom (algebraMap K L))) := by
  obtain ⟨b, rfl⟩ := exists_powerSeries_of_monic_root a hm hz
  let t := parameter a K
  let j := PowerSeries.map (algebraMap K L)
  let f := mapRingHom (algebraMap K L)
  let k := (aeval (j t) (R := L)).toRingHom
  let i := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
  have hiff (p : K[X][X]) : eval₂ (aeval t).toRingHom b p = 0 ↔
      eval₂ (parameterMap a K) (i b) p = 0 := by
    rw [parameterMap_eq, ← hom_eval₂]
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
  have he : eval₂ k (j b) (g.map f) = 0 :=
    (eval₂_seriesMap_map L g t b).trans ((congrArg j ((hiff g).mpr hz)).trans (map_zero j))
  have hmin (q : L[X][X]) (hq : q.Monic)
      (hr : eval₂ k (j b) q = 0) : g.natDegree ≤ q.natDegree := by
    obtain ⟨r, hm', hd, hr'⟩ := exists_monic_equation_of_seriesMap_root
      (t := t) (b := b) hq hr
    rw [← hd]
    exact natDegree_le_of_common_root (parameterMap_injective a K) hm hi hm'.ne_zero hz
      ((hiff r).mp hr')
  refine (hm.map f).irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · intro h
    rw [h, eval₂_one] at he
    exact one_ne_zero he
  intro q r hq hr hqr
  have hd := congrArg natDegree hqr
  rw [hq.natDegree_mul hr, hm.natDegree_map] at hd
  rw [← hqr, eval₂_mul] at he
  rcases mul_eq_zero.mp he with h | h
  · have := hmin q hq h
    omega
  · have := hmin r hr h
    omega

end HilbertianFields.Haran

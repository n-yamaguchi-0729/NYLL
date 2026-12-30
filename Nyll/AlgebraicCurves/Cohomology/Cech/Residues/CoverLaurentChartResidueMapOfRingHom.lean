/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.HahnSeries.Basic
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LaurentChart
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverKaehler

/-! # Differential expansions under coefficient change -/

public section

universe u v

namespace TwoChartCech.Cover.LaurentChart

variable {R S : Type u} [CommRing R] [CommRing S]
  {𝒰 : Cover.{u, v} R} {𝒲 : Cover.{u, v} S}
  (τ : R →+* S) (φ : 𝒰.A01 →+* 𝒲.A01)
  (h : φ.comp (algebraMap R 𝒰.A01) = (algebraMap S 𝒲.A01).comp τ)
  (Λ : 𝒰.LaurentChart) (Λ' : 𝒲.LaurentChart)
  (hΛ : ∀ y : 𝒰.A01, Λ'.expand (φ y) = (Λ.expand y).map τ)

include hΛ in
theorem expandKaehler_mapOfRingHom (η : Ω[𝒰.A01⁄R]) :
    let := Λ.expandModule
    let := Λ'.expandModule
    Λ'.expandKaehler (KaehlerDifferential.mapOfRingHom τ φ h η) = (Λ.expandKaehler η).map τ := by
  intro src dst
  induction η using KaehlerDifferential.monomial_induction with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero]
  | sum x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    exact (HahnSeries.map_add τ.toAddMonoidHom).symm
  | basic a b =>
    rw [KaehlerDifferential.mapOfRingHom_smul_D, expandKaehler_smul_D, expandKaehler_smul_D,
      hΛ, hΛ, ← LaurentSeries.map_derivative]
    exact (HahnSeries.map_mul τ.toNonUnitalRingHom).symm

include hΛ in
theorem residue_mapOfRingHom (η : Ω[𝒰.A01⁄R]) :
    Λ'.residue (KaehlerDifferential.mapOfRingHom τ φ h η) = τ (Λ.residue η) := by
  let := Λ.expandModule
  let := Λ'.expandModule
  simp only [residue_apply, expandKaehler_mapOfRingHom τ φ h Λ Λ' hΛ, HahnSeries.map_coeff]

end TwoChartCech.Cover.LaurentChart

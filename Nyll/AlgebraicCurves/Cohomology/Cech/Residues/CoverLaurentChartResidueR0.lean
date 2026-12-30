/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Kaehler.Basic
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LaurentChart
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverKaehler

/-! # Regularity of the full differential expansion -/

public section

universe u v

namespace TwoChartCech.Cover.LaurentChart

variable {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R}
  (Λ : 𝒰.LaurentChart) (h : Λ.IsRegular 𝒰.ρ0)

include h in
theorem expandKaehler_r0_mem (ω : Ω[𝒰.A0⁄R]) :
    let := Λ.expandModule
    Λ.expandKaehler (𝒰.kaehler.r0 ω) ∈ (HahnSeries.ofPowerSeries ℤ R).range := by
  intro action
  induction ω using KaehlerDifferential.monomial_induction with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | sum x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | basic a b =>
    obtain ⟨p, hp⟩ := h b
    rw [kaehler_r0_smul_D, expandKaehler_smul_D, ← hp, LaurentSeries.derivative_ofPowerSeries]
    exact mul_mem (h a) ⟨_, rfl⟩

include h in
theorem residue_r0 (ω : Ω[𝒰.A0⁄R]) : Λ.residue (𝒰.kaehler.r0 ω) = 0 := by
  let := Λ.expandModule
  obtain ⟨p, hp⟩ := Λ.expandKaehler_r0_mem h ω
  exact (congrArg (LaurentSeries.residue R) hp.symm).trans (LaurentSeries.residue_ofPowerSeries R p)

end TwoChartCech.Cover.LaurentChart

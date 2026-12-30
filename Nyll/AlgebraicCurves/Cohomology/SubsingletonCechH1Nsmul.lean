/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.CechRiemannRochGenusReached
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllAddEqOrd

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.AdicValuationSubLeRiemannGenus

/-! # Eventual vanishing by injection into the adelic quotient -/

public section

namespace AlgebraicCurve

theorem exists_forall_subsingleton_cechH1_nsmul_of_degree_pos_of_riemannGenusReachedAt
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(riemannRochSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (hγ : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (_h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) (hD : 0 < Divisor.degree D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (cechH1 S₀ S₁ ((n : ℤ) • D)) := by
  obtain ⟨p, _⟩ := h₀
  have : Nonempty (Place K F) := ⟨p⟩
  have : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) :=
    ‹FiniteDimensional K ↥(riemannRochSpace (0 : Divisor K F))›
  refine ⟨(γ + D₀.degree).toNat, fun n hn => ?_⟩
  let E := (n : ℤ) • D
  have zero := omegaSpace_bot_of_large_degree hγ E (by
    unfold E
    rw [map_sub, le_sub_iff_add_le, map_zsmul, smul_eq_mul]
    exact (show γ + D₀.degree ≤ (n : ℤ) by omega).trans
      (le_mul_of_one_le_right (Int.natCast_nonneg n) (show 1 ≤ D.degree by omega)))
  have := finite_H1_of_genusReached hγ E
  have : Subsingleton (H1 E) := Module.finrank_zero_iff.mp (by
    rw [← indexOfSpecialty_eq_finrank_H1, ← finrank_omegaSpace_eq_indexOfSpecialty, zero,
      finrank_bot])
  exact (cechH1ToH1_injective hcover E).subsingleton

end AlgebraicCurve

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
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusNsmulSingle
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusReachedAtEq
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1

import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental

/-! # Stabilization of the dimension of multiples of a pole divisor -/

public section

namespace AlgebraicCurve

/-- A divisor dominating a point eventually reaches the Riemann genus. Computing
the specialty of zero identifies the intercept with the adelic genus. -/
private theorem stable_dimension_of_single_le
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (hc : ConstantsAreBase K F)
    (D : Divisor K F) (v : Place K F) (hv : Finsupp.single v 1 ≤ D)
    (hD : 0 ≤ D) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N, M ≤ N →
      (ell (N • D) : ℤ) = N * Divisor.degree D + 1 - genusFF K F := by
  obtain ⟨places, finite, γ, B, reached⟩ := stichtenothGenusExists_of_isCurveOver hc
  have origin := (indexOfSpecialty_eq_of_genusReached reached 0).2
  rw [indexOfSpecialty_eq_finrank_H1, ell_zero_eq_one_of_constantsAreBase hc,
    map_zero] at origin
  obtain ⟨m, stable⟩ :=
    exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists reached v
  refine ⟨m + 1, Nat.succ_pos m, fun n hn => ?_⟩
  have bound : (m : ℤ) • Finsupp.single v 1 ≤ n • D := by
    rw [natCast_zsmul]
    exact (nsmul_le_nsmul_right hv m).trans (nsmul_le_nsmul_left hD (Nat.le_of_succ_le hn))
  have formula := stable.eq_of_ge bound
  rw [map_nsmul, nsmul_eq_mul] at formula
  unfold genusFF
  omega

theorem exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ell (0 : Divisor K F) = 1 ∧
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N, M ≤ N →
      (ell (N • D) : ℤ) = N * Divisor.degree D + 1 - genusFF K F := by
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField hx inferInstance
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_finiteDimensional_adjoin_simple (x := x) inferInstance
  have hc := constantsAreBase_of_isAlgClosed_of_transcendental x hx
  classical
  obtain ⟨v, hv⟩ := Place.exists_ord_neg_of_transcendental_of_finiteDimensional x hx
  have effective : 0 ≤ D := fun w => (le_max_left _ _).trans_eq (hD w).symm
  refine ⟨ell_zero_eq_one_of_constantsAreBase hc, stable_dimension_of_single_le hc D v ?_ effective⟩
  intro w
  rw [Finsupp.single_apply, hD]
  split_ifs with h
  · subst w
    exact le_max_of_le_right (by omega)
  · exact le_max_left _ _

end AlgebraicCurve

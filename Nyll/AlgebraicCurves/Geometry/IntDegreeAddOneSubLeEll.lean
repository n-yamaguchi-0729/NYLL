/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Kaehler.TranscendentalSeparable
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate

/-! # A uniform lower bound on the dimension of Riemann–Roch spaces -/

public section

universe u v

namespace AlgebraicCurve

/-- A place excludes algebraicity, so the separating coordinate theorem applies without
a perfection hypothesis on the ground field. -/
theorem genusWitnessOfPlace (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] [Nonempty (Place K F)] :
    StichtenothGenusExists K F := by
  have : Algebra.Transcendental K F := by
    obtain ⟨v⟩ := ‹Nonempty (Place K F)›
    apply Algebra.transcendental_iff_not_isAlgebraic.mpr
    intro alg
    apply v.ne_top'
    refine ValuationSubring.ext _ _ fun x => iff_of_true ?_ (ValuationSubring.mem_top x)
    exact v.mem_toValuationSubring_of_isIntegral
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.tower_top
  obtain ⟨_, tr, fin, sep⟩ :=
    exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
    (K := K) (F := F) IsCurveOver.kaehler_free_rank_one.2
  obtain ⟨_, _, _, _, -⟩ :=
    FunctionField.exists_finite_separable_ratFunc_algebra_with_X_eq tr fin sep
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  exact RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower K F

theorem exists_int_forall_degree_add_one_sub_le_ell
    (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    ∃ γ : ℤ, ∀ D : Divisor K F, Divisor.degree D + 1 - γ ≤ (ell D : ℤ) := by
  cases isEmpty_or_nonempty (Place K F) with
  | inl empty =>
    refine ⟨1, fun D => ?_⟩
    rw [Subsingleton.elim D 0, map_zero, zero_add, sub_self]
    exact Int.natCast_nonneg _
  | inr places =>
    obtain ⟨_, _, g, _, attained⟩ := genusWitnessOfPlace K F
    refine ⟨g, fun D => ?_⟩
    have bound := attained.isMax D
    omega

end AlgebraicCurve

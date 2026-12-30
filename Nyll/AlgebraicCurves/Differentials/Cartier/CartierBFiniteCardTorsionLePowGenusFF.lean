/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.FiniteCardTorsionLePowFinrank
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDiffsEqGenusFF
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental

/-! # The genus bound for geometric p-torsion -/

public section

namespace AlgebraicCurve.CartierB

universe u v

theorem finite_and_card_torsion_le_pow_genusFF
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    [FiniteDimensional K (AlgebraicCurve.regularDiffs K F)]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (hg : Module.finrank K (AlgebraicCurve.regularDiffs K F) = AlgebraicCurve.genusFF K F) :
    Finite (AlgebraicCurve.Pic0.torsion K F p) ∧
      Nat.card (AlgebraicCurve.Pic0.torsion K F p) ≤ p ^ AlgebraicCurve.genusFF K F := by
  rw [← hg]
  exact finite_and_card_torsion_le_pow_finrank (K := K) p x

/-- Over algebraically closed constants the genus formula and a separating
parameter supply all the auxiliary data for the torsion estimate. -/
theorem finite_and_card_torsion_le_pow_genusFF_of_isAlgClosed
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Finite (Pic0.torsion K F p) ∧ Nat.card (Pic0.torsion K F p) ≤ p ^ genusFF K F := by
  obtain ⟨finite, genus⟩ := finite_and_finrank_regularDiffs_eq_genusFF_of_isAlgClosed
    (K := K) (F := F)
  obtain ⟨t, -, degree, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  exact finite_and_card_torsion_le_pow_genusFF p t genus

end AlgebraicCurve.CartierB

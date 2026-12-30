/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients

public import Nyll.AlgebraicCurves.Differentials.Logarithmic.DlogMemRegularDifferentials
public import Nyll.AlgebraicCurves.Differentials.Regular.RegularDiffsEqRegularDifferentialsPerfectField
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

/-!
# Order criterion for the logarithmic differential
-/

public section

universe u v
open KaehlerDifferential AlgebraicCurve
open AlgebraicCurves.Differentials.Proofs.RegularDiffs_eq_regularDifferentials_of_perfectField.S33PF

theorem _root_.AlgebraicCurve.isRegularDiff_dlog_of_dvd_ord
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {g : F} (hdvd : ∀ v : AlgebraicCurve.Place K F, (p : ℤ) ∣ v.ord g) :
    AlgebraicCurve.IsRegularDiff K F (g⁻¹ • D K F g) := by
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_finiteDimensional_adjoin_simple
      (inferInstance : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : ∀ w : Place K F, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  change g⁻¹ • D K F g ∈ {ω : Ω[F⁄K] | IsRegularDiff K F ω}
  rw [regularCarrier]
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero, smul_zero]
    exact (regularDifferentials K F).zero_mem
  · exact dlog_mem_regularDifferentials_of_forall_dvd_ord K F p hg hdvd

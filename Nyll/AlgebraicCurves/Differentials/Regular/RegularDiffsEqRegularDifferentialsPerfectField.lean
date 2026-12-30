module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry


/-!
# Regular forms and the order criterion over perfect fields
-/

public section

namespace AlgebraicCurves.Differentials.Proofs.RegularDiffs_eq_regularDifferentials_of_perfectField

open AlgebraicCurve KaehlerDifferential

namespace S33PF

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem regularCarrier [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    {ω : Ω[F⁄K] | IsRegularDiff K F ω} = (regularDifferentials K F : Set Ω[F⁄K]) := by
  ext ω
  change IsRegularDiff K F ω ↔ ω ∈ regularDifferentials K F
  rw [isRegularDiff_iff, mem_regularDifferentials_iff]
  apply forall_congr'
  intro v
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  rw [v.ordDiff_eq_ordDifferential_of_perfectField]
  change 0 ≤ v.ord (v.differentialCoeff ω) ↔ _
  have unique : ∀ a : F, ω = a • v.dCoord ↔ v.differentialCoeff ω = a := by
    intro a
    refine ⟨fun ha => v.differentialCoeff_unique ha, ?_⟩
    rintro rfl
    exact (v.differentialCoeff_smul_dCoord ω).symm
  simp only [unique]
  constructor
  · exact fun h => ⟨_, v.integral_iff_order.mpr h, rfl⟩
  · rintro ⟨a, ha, e⟩
    rw [e]
    exact v.integral_iff_order.mp ha

theorem regularDiffs_eq [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    regularDiffs K F = regularDifferentials K F := by
  rw [regularDiffs_eq_span, regularCarrier, Submodule.span_eq]

end S33PF

theorem _root_.AlgebraicCurve.regularDiffs_eq_regularDifferentials_of_perfectField {K F : Type*}
  [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] :
    AlgebraicCurve.regularDiffs K F = AlgebraicCurve.regularDifferentials K F := by
  exact S33PF.regularDiffs_eq
end AlgebraicCurves.Differentials.Proofs.RegularDiffs_eq_regularDifferentials_of_perfectField

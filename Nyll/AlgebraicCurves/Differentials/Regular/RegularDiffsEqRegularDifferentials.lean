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

public import Nyll.AlgebraicCurves.Differentials.Regular.RegularDiffsEqRegularDifferentialsPerfectField

/-!
# Regular forms and the order criterion in characteristic zero
-/

public section

namespace AlgebraicCurves.Differentials.Proofs.RegularDiffs_eq_regularDifferentials

open AlgebraicCurve KaehlerDifferential

namespace S12R

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem regularDiffs_eq [CharZero K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    regularDiffs K F = regularDifferentials K F := by
  rw [regularDiffs_eq_span,
    RegularDiffs_eq_regularDifferentials_of_perfectField.S33PF.regularCarrier, Submodule.span_eq]

end S12R

theorem _root_.AlgebraicCurve.regularDiffs_eq_regularDifferentials {K F : Type*} [Field K] [Field
  F] [Algebra K F]
    [CharZero K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] :
    AlgebraicCurve.regularDiffs K F = AlgebraicCurve.regularDifferentials K F := by
  exact S12R.regularDiffs_eq
end AlgebraicCurves.Differentials.Proofs.RegularDiffs_eq_regularDifferentials

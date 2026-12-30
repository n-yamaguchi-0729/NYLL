/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField

/-! # Integral coefficients in a uniformizer basis -/

@[expose] public section

namespace AlgebraicCurve.Place

theorem ord_nonneg_of_D_eq_smul_D_of_ord_eq_one {K F : Type*} [Field K]
  [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K F)
      {t : F}
    (ht : v.ord t = 1) {f : F} (hf : 0 ≤ v.ord f) {g : F}
    (hg : KaehlerDifferential.D K F f = g • KaehlerDifferential.D K F t) :
    0 ≤ v.ord g := by
  have bound := ord_diffCoeff_D_nonneg_of_perfectField x v ht hf
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  rwa [hg, diffCoeff_smul_D_eq_of_ord_eq_one x v ht] at bound

end AlgebraicCurve.Place

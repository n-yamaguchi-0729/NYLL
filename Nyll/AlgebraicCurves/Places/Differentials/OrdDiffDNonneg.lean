/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module


public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonneg

/-! # Differentials of functions regular at a place -/

public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [CharZero K] (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]

include x in
theorem ordDiff_D_nonneg (v : Place K F) {f : F} (hf : 0 ≤ v.ord f) : 0 ≤ v.ordDiff (D K F f) := by
  rw [v.ordDiff_def]
  exact Place.ord_diffCoeff_D_nonneg_of_perfectField x v
    (v.ord_uniformizer) hf

end AlgebraicCurve.Place

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular

/-! # Uniformizer coordinates for differentials -/

@[expose] public section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Use the uniformizer that already defines the differential coordinate. -/
noncomputable def dCoordFn (v : Place K F) : F := v.uniformizer

theorem ord_dCoordFn (v : Place K F) : v.ord v.dCoordFn = 1 := v.ord_uniformizer

theorem dCoord_eq_D_dCoordFn (v : Place K F) :
    v.dCoord = KaehlerDifferential.D K F v.dCoordFn := rfl

end AlgebraicCurve.Place

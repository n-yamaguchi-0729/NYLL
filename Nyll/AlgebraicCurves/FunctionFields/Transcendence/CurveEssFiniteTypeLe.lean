/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveEssFiniteTypeIntermediateField

/-! # Descending a function field along an inclusion inside a common overfield -/

public section

namespace AlgebraicCurve

theorem isCurveOver_and_essFiniteType_of_le_of_transcendental_mem
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed K]
    (E F : IntermediateField K Ω) (hEF : E ≤ F) (t : Ω) (htE : t ∈ E) (ht : Transcendental K t)
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F) :
    AlgebraicCurve.IsCurveOver K E ∧ Algebra.EssFiniteType K E ∧
      (∃ y : E, Transcendental K y ∧ FiniteDimensional (IntermediateField.adjoin K ({y} : Set E))
        E) := by
  refine curve_of_embedded_coordinate (IntermediateField.inclusion hEF) ⟨t, htE⟩ ?_ hfg
  exact (transcendental_algebraMap_iff (R := K) (S := F) (A := Ω)
    (algebraMap F Ω).injective).mp ht

end AlgebraicCurve

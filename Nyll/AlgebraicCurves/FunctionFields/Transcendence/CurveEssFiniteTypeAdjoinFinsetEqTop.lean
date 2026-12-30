/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.AlgebraicClosure

/-! # A finite set of generators algebraic over one coordinate -/

public section

namespace AlgebraicCurves.FunctionFields.Proofs
namespace IsCurveOver_and_essFiniteType_and_exists_of_adjoin_finset_eq_top_of_isAlgebraic
namespace IsCurveOfAlgGen

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A finite generating set for the field suffices for essential finite type. -/
theorem essFiniteType (S : Finset F) (hS : IntermediateField.adjoin K (S : Set F) = ⊤) :
    Algebra.EssFiniteType K F :=
  IntermediateField.fg_top_iff.mp ⟨S, hS⟩

/-- The degree over the parameter field is finite even if the parameter is constant. -/
theorem finiteDimensional_adjoin_t (S : Finset F) (hS : IntermediateField.adjoin K (S : Set F) = ⊤)
  (t : F)
    (halg : ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) s) :
    FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := by
  let L := IntermediateField.adjoin K ({t} : Set F)
  have generates : IntermediateField.adjoin L (S : Set F) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hS
  have : Algebra.EssFiniteType L F := essFiniteType S generates
  have : Algebra.IsAlgebraic L F := by
    have closed : (⊤ : IntermediateField L F) ≤ algebraicClosure L F := by
      rw [← generates, IntermediateField.adjoin_le_iff]
      intro z hz
      exact mem_algebraicClosure_iff.mpr (halg z hz)
    exact ⟨fun z => mem_algebraicClosure_iff.mp (closed IntermediateField.mem_top)⟩
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end IsCurveOfAlgGen
end IsCurveOver_and_essFiniteType_and_exists_of_adjoin_finset_eq_top_of_isAlgebraic
end AlgebraicCurves.FunctionFields.Proofs

namespace AlgebraicCurve

open AlgebraicCurves.FunctionFields.Proofs
open IsCurveOver_and_essFiniteType_and_exists_of_adjoin_finset_eq_top_of_isAlgebraic.IsCurveOfAlgGen

theorem isCurveOver_and_essFiniteType_and_exists_of_adjoin_finset_eq_top_of_isAlgebraic
    (K F : Type) [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (S : Finset F) (hS : IntermediateField.adjoin K (S : Set F) = ⊤)
    (t : F) (ht : Transcendental K t)
    (halg : ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) s) :
    AlgebraicCurve.IsCurveOver K F ∧ Algebra.EssFiniteType K F ∧
      (∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set F))
        F) :=
  by
    have hd := finiteDimensional_adjoin_t S hS t halg
    exact ⟨isCurveOver_of_transcendental_of_perfectField ht hd, essFiniteType S hS, t, ht, hd⟩

end AlgebraicCurve

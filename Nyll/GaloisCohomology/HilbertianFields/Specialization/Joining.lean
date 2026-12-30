/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Point
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Joining two independent tuples

A tuple over a rational function field can be joined to the parameters
generating that field. Both relative separable closedness and algebraic
independence refer to the resulting combined tuple.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {K E L ι κ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- Join a transcendence basis generating a rational function field and
a Hilbert point over that rational function field. -/
theorem IsHilbertPoint.sumElim {x : ι → L} {y : κ → E}
    (hy : IsHilbertPoint L y) (hx : AlgebraicIndependent K x) (hL : adjoin K (Set.range x) = ⊤) :
    IsHilbertPoint K (Sum.elim y (algebraMap L E ∘ x)) := by
  refine ⟨hx.sumElim_comp hy.independent, ?_⟩
  let f := IsScalarTower.toAlgHom K L E
  have he : f.fieldRange = adjoin K (Set.range (algebraMap L E ∘ x)) := by
    rw [AlgHom.fieldRange_eq_map, ← hL, adjoin_map, Set.range_comp]
    rfl
  have h : (adjoin L (Set.range y)).restrictScalars K =
      adjoin K (Set.range (Sum.elim y (algebraMap L E ∘ x))) := by
    rw [restrictScalars_adjoin_of_algEquiv f.equivFieldRange (funext fun _ => rfl),
      he, adjoin_adjoin_left, Set.Sum.elim_range, Set.union_comm]
  rw [← h]
  exact hy.mem

end HilbertianFields

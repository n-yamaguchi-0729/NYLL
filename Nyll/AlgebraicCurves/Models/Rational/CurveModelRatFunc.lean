/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction
public import Nyll.AlgebraicCurves.Models.Charts.ProperSmoothPlacesAffineCoverGlued

public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # The glued model of the rational function field -/

@[expose] public section

open CategoryTheory IntermediateField AlgebraicCurve

universe u

theorem AlgebraicCurve.CurveModel.exists_curveModel_ratFunc
    (κ : Type u) [Field κ] [IsAlgClosed κ] [Fact ((RatFunc.X : RatFunc κ) ≠ 0)] :
    ∃ (M : CurveModel κ (RatFunc κ)) (e : M.C ≅ CurveModel.glued κ (RatFunc.X : RatFunc κ)),
      e.hom ≫ CurveModel.gluedToBase κ (RatFunc.X : RatFunc κ) = M.toBase := by
  have : FiniteDimensional κ⟮(RatFunc.X : RatFunc κ)⟯ (RatFunc κ) := by
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  have : Algebra.IsSeparable κ⟮(RatFunc.X : RatFunc κ)⟯ (RatFunc κ) := by
    rw [RatFunc.adjoin_X]
    constructor
    intro x
    let y : (⊤ : IntermediateField κ (RatFunc κ)) := ⟨x, IntermediateField.mem_top⟩
    change IsSeparable _ (algebraMap (⊤ : IntermediateField κ (RatFunc κ)) (RatFunc κ) y)
    exact isSeparable_algebraMap _
  exact ⟨CurveModel.ofSeparatingParameter κ RatFunc.X RatFunc.transcendental_X,
    Iso.refl _, Category.id_comp _⟩

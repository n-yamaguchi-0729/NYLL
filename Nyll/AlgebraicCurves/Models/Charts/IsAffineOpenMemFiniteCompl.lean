/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinsetField
public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen

/-! # Cofinite affine neighbourhoods on a smooth proper curve -/

public section

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicCurve.exists_isAffineOpen_forall_mem_and_finite_compl
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) :
    ∃ U : C.Opens, IsAffineOpen U ∧ (∀ x ∈ F, x ∈ U) ∧ ((U : Set C)ᶜ).Finite := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain ⟨U, aff, mem, _⟩ :=
      exists_isAffineOpen_mem_and_subset (X := C) (x := genericPoint C) (U := ⊤) trivial
    exact ⟨U, aff, fun y hy => (Finset.notMem_empty y hy).elim,
      AlgebraicCurve.finite_compl_of_isOpen c U ⟨_, mem⟩⟩
  · obtain ⟨V, aff, all⟩ := AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset_of_field c F
    exact ⟨V, aff, all, AlgebraicCurve.finite_compl_of_isOpen c V ⟨x, all x hx⟩⟩

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Data.Finset.Basic

/-!
# Finite products of morphisms stable under base change

A finite product of morphisms can be assembled by changing one factor
at a time. Each such change is a base change of one of the original
arrows. We will use this for both étaleness and surjectivity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

variable {C : Type*} [Category* C] {J : Type*} [HasProductsOfShape J C]

private theorem isPullback_piMap {A B : J → C} (f : ∀ j, A j ⟶ B j)
    (i : J) (hi : ∀ j, j ≠ i → IsIso (f j)) :
    IsPullback (Pi.π A i) (Limits.Pi.map f) (f i) (Pi.π B i) := by
  classical
  apply IsPullback.mk' (Pi.map_π f i).symm
  · intro T a b ha hb
    apply Pi.hom_ext
    intro j
    by_cases hj : j = i
    · subst j
      exact ha
    have := hi j hj
    apply (cancel_mono (f j)).mp
    rw [Category.assoc, Category.assoc, ← Pi.map_π, ← Category.assoc, hb, Category.assoc]
  intro T a b hab
  let l (j : J) : T ⟶ A j :=
    if h : j = i then h.symm ▸ a else
      have := hi j h
      b ≫ Pi.π B j ≫ inv (f j)
  have hli : l i = a := by simp only [l, dite_eq_left rfl]
  refine ⟨Pi.lift l, (Pi.lift_comp_π l i).trans hli, ?_⟩
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc]
  by_cases hj : j = i
  · subst j
    rw [hli, hab]
  have := hi j hj
  simp only [l, dite_eq_right hj, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem piMap_of_finite_support
    (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {A B : J → C} (f : ∀ j, A j ⟶ B j) (hf : ∀ j, P (f j))
    (s : Finset J) (hs : ∀ j, j ∉ s → IsIso (f j)) : P (Limits.Pi.map f) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
    have (j : J) : IsIso (f j) := hs j (Finset.notMem_empty j)
    exact P.of_isIso _
  | @insert i s _ ih =>
    have h (j : J) : ∃ (M : C) (g : A j ⟶ M) (r : M ⟶ B j),
        g ≫ r = f j ∧ P g ∧ P r ∧ (j ≠ i → IsIso g) ∧ (j ∉ s → IsIso r) := by
      by_cases hj : j = i
      · exact ⟨B j, f j, 𝟙 _, Category.comp_id _, hf j, P.id_mem _,
          fun h ↦ (h hj).elim, fun _ ↦ inferInstance⟩
      exact ⟨A j, 𝟙 _, f j, Category.id_comp _, P.id_mem _, hf j, fun _ ↦ inferInstance,
        fun h ↦ hs j (by rw [Finset.mem_insert]; exact not_or.mpr ⟨hj, h⟩)⟩
    choose M g r he hg hr hg' hr' using h
    have h₁ : P (Limits.Pi.map g) :=
      MorphismProperty.of_isPullback (isPullback_piMap g i hg') (hg i)
    have h₂ := ih r hr hr'
    have hcomp := P.comp_mem _ _ h₁ h₂
    rw [Limits.Pi.map_comp_map, show (fun j ↦ g j ≫ r j) = f from funext he] at hcomp
    exact hcomp

/-- Finite products preserve any multiplicative morphism property stable
under base change. -/
theorem finite_piMap_mem [Finite J]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {A B : J → C} (f : ∀ j, A j ⟶ B j) (hf : ∀ j, P (f j)) :
    P (Limits.Pi.map f) := by
  let _ := Fintype.ofFinite J
  exact piMap_of_finite_support P f hf Finset.univ fun j h ↦ (h (Finset.mem_univ j)).elim

end EtaleHomotopy

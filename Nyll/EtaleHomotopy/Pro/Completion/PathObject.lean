/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Nyll.EtaleHomotopy.Pro.Completion.Interval
public import Nyll.EtaleHomotopy.Pro.Homotopy.Realization

/-!
# Simplicial path objects

Evaluation at zero is a simplicial deformation retraction, without any
fibrancy requirement. This will allow pointed homotopies to be compared
directly in the localization at weak equivalences.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialPath

variable {X Y Z : SSet.{u}}

/-- The internal function complex from the standard interval. -/
abbrev paths (Y : SSet.{u}) : SSet.{u} := (ihom Δ[1]).obj Y

/-- The path object represents the cylinder functor. -/
def transpose : (X ⊗ Δ[1] ⟶ Y) ≃ (X ⟶ paths Y) where
  toFun f := curry ((β_ X Δ[1]).inv ≫ f)
  invFun g := (β_ X Δ[1]).hom ≫ uncurry g
  left_inv f := by
    change (β_ X Δ[1]).hom ≫ uncurry (curry _) = _
    rw [uncurry_curry, Iso.hom_inv_id_assoc]
  right_inv g := by
    change curry ((β_ X Δ[1]).inv ≫ (β_ X Δ[1]).hom ≫ uncurry g) = _
    rw [Iso.inv_hom_id_assoc, curry_uncurry]

/-- Transposition is natural in the parameter space. -/
theorem transpose_precomp (f : Z ⟶ X) (p : X ⊗ Δ[1] ⟶ Y) :
    transpose (f ▷ Δ[1] ≫ p) = f ≫ transpose p := by
  change curry ((β_ Z Δ[1]).inv ≫ f ▷ Δ[1] ≫ p) = f ≫ curry ((β_ X Δ[1]).inv ≫ p)
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc, curry_natural_left]

/-- Evaluation of a path at its time parameter. -/
def eval (Y : SSet.{u}) : paths Y ⊗ Δ[1] ⟶ Y := transpose.symm (𝟙 _)

/-- Evaluating a transpose gives back the original cylinder map. -/
theorem transpose_eval (p : X ⊗ Δ[1] ⟶ Y) : transpose p ▷ Δ[1] ≫ eval Y = p := by
  apply transpose.injective
  rw [transpose_precomp, eval, Equiv.apply_symm_apply, Category.comp_id]

/-- The constant paths. -/
def constant (Y : SSet.{u}) : Y ⟶ paths Y := transpose (fst Y Δ[1])

/-- Evaluation at the initial endpoint. -/
def start (Y : SSet.{u}) : paths Y ⟶ Y := SSet.ι₀ ≫ eval Y

/-- Evaluation at the final endpoint. -/
def finish (Y : SSet.{u}) : paths Y ⟶ Y := SSet.ι₁ ≫ eval Y

/-- Restriction of a transposed homotopy to zero. -/
theorem transpose_start (p : X ⊗ Δ[1] ⟶ Y) : transpose p ≫ start Y = SSet.ι₀ ≫ p := by
  rw [start, ← SSet.ι₀_comp_assoc, transpose_eval]

/-- Restriction of a transposed homotopy to one. -/
theorem transpose_finish (p : X ⊗ Δ[1] ⟶ Y) : transpose p ≫ finish Y = SSet.ι₁ ≫ p := by
  rw [finish, ← SSet.ι₁_comp_assoc, transpose_eval]

/-- The start of a constant path is the given point. -/
theorem constant_start (Y : SSet.{u}) : constant Y ≫ start Y = 𝟙 _ := by
  rw [constant, transpose_start, SSet.ι₀_fst]

/-- The end of a constant path is the given point. -/
theorem constant_finish (Y : SSet.{u}) : constant Y ≫ finish Y = 𝟙 _ := by
  rw [constant, transpose_finish, SSet.ι₁_fst]

/-- Deform each path to its constant initial segment by varying the truncation time. -/
def contract (Y : SSet.{u}) : SSet.Homotopy (start Y ≫ constant Y) (𝟙 _) where
  h := transpose (truncate (paths Y) ≫ eval Y)
  h₀ := by
    rw [← transpose_precomp, ← Category.assoc, truncate_zero, Category.assoc,
      constant, ← transpose_precomp]
    rfl
  h₁ := by
    rw [← transpose_precomp, ← Category.assoc, truncate_one, Category.id_comp, eval,
      Equiv.apply_symm_apply]
    rfl
  rel := by
    refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

/-- Initial evaluation becomes invertible upon passing to the homotopy category. -/
theorem weakEquivalence_start (Y : SSet.{u}) : simplicialWeakEquivalences (start Y) :=
  simplicialWeakEquivalence_of_deformation (constant_start Y) (contract Y)

end EtaleHomotopy.SimplicialPath

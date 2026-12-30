/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderPairMap

/-!
# The three faces of a relative cylinder

The wall and the two ends cover the relative cylinder subcomplex.
Restriction to each piece commutes strictly with a map of pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeCylinder

variable {A X A' X' Y : SSet.{u}} (i : A ⟶ X)

/-- Inclusion of the wall over the subspace. -/
def wall : A ⊗ Δ[1] ⟶ (side i).toSSet :=
  SSet.Subcomplex.lift (i ▷ Δ[1]) (le_trans le_sup_left le_sup_left)

/-- Inclusion of the initial end. -/
def side₀ : X ⟶ (side i).toSSet :=
  SSet.Subcomplex.lift SSet.ι₀ (le_trans le_sup_right le_sup_left)

/-- Inclusion of the final end. -/
def side₁ : X ⟶ (side i).toSSet :=
  SSet.Subcomplex.lift SSet.ι₁ le_sup_right

@[reassoc]
theorem wall_ι : wall i ≫ (side i).ι = i ▷ Δ[1] := rfl

@[reassoc]
theorem side₀_ι : side₀ i ≫ (side i).ι = SSet.ι₀ := rfl

@[reassoc]
theorem side₁_ι : side₁ i ≫ (side i).ι = SSet.ι₁ := rfl

@[reassoc]
theorem ι₀_wall : SSet.ι₀ ≫ wall i = i ≫ side₀ i := rfl

@[reassoc]
theorem ι₁_wall : SSet.ι₁ ≫ wall i = i ≫ side₁ i := rfl

theorem side_cases {m : SimplexCategoryᵒᵖ} (x : (side i).toSSet.obj m) :
    (∃ y, (wall i).app m y = x) ∨ (∃ y, (side₀ i).app m y = x) ∨
      (∃ y, (side₁ i).app m y = x) := by
  obtain ⟨x, hx⟩ := x
  rcases hx with (⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr (Or.inl ⟨y, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, rfl⟩)

theorem side_ext {f g : (side i).toSSet ⟶ Y} (h : wall i ≫ f = wall i ≫ g)
    (h₀ : side₀ i ≫ f = side₀ i ≫ g) (h₁ : side₁ i ≫ f = side₁ i ≫ g) : f = g := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rcases side_cases i x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact congrArg (fun k : A ⊗ Δ[1] ⟶ Y ↦ k.app _ y) h
  · exact congrArg (fun k : X ⟶ Y ↦ k.app _ y) h₀
  · exact congrArg (fun k : X ⟶ Y ↦ k.app _ y) h₁

variable {i} {i' : A' ⟶ X'} {a : A' ⟶ A} {b : X' ⟶ X} (s : CommSq a i' i b)

@[reassoc]
theorem wall_mapSide : wall i' ≫ mapSide s = a ▷ Δ[1] ≫ wall i := by
  apply (cancel_mono (side i).ι).mp
  rw [Category.assoc, (sideSquare s).w, Category.assoc, wall_ι]
  rw [← Category.assoc, wall_ι, ← comp_whiskerRight, ← s.w, comp_whiskerRight]

@[reassoc]
theorem side₀_mapSide : side₀ i' ≫ mapSide s = b ≫ side₀ i := rfl

@[reassoc]
theorem side₁_mapSide : side₁ i' ≫ mapSide s = b ≫ side₁ i := rfl

end EtaleHomotopy.RelativeCylinder

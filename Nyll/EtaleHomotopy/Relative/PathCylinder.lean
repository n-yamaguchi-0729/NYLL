/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathMap

/-!
# Applying a homotopy to every point of a path

Interchanging the homotopy and evaluation parameters gives the
cylinder on a path object. It preserves both endpoint restrictions
and the constant-path section for the whole homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialPath

variable {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y)

/-- Interchange the homotopy and path parameters. -/
def swapTimes (X : SSet.{u}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun p ↦ ((p.1.1, p.2), p.1.2)
  naturality _ _ _ := rfl

/-- Evaluation in the second parameter leaves the homotopy time unchanged. -/
def sweep (X : SSet.{u}) : (paths X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
  swapTimes (paths X) ≫ eval X ▷ Δ[1]

/-- Evaluation of a family of constant paths. -/
theorem constant_sweep (X : SSet.{u}) :
    (constant X ▷ Δ[1]) ▷ Δ[1] ≫ sweep X = fst _ _ := by
  have e : (constant X ▷ Δ[1]) ▷ Δ[1] ≫ swapTimes (paths X) =
      swapTimes X ≫ (constant X ▷ Δ[1]) ▷ Δ[1] := rfl
  rw [sweep, ← Category.assoc, e, Category.assoc, ← comp_whiskerRight, constant, transpose_eval]
  rfl

/-- The homotopy obtained by applying the given homotopy pointwise along paths. -/
def cylinder : paths X ⊗ Δ[1] ⟶ paths Y := transpose (sweep X ≫ H)

/-- Homotopy at time zero on paths. -/
theorem zero_cylinder : SSet.ι₀ ≫ cylinder H = map (SSet.ι₀ ≫ H) := by
  have e : SSet.ι₀ ▷ Δ[1] ≫ sweep X = eval X ≫ SSet.ι₀ := rfl
  rw [cylinder, ← transpose_precomp, ← Category.assoc, e, Category.assoc, map]

/-- Homotopy at time one on paths. -/
theorem one_cylinder : SSet.ι₁ ≫ cylinder H = map (SSet.ι₁ ≫ H) := by
  have e : SSet.ι₁ ▷ Δ[1] ≫ sweep X = eval X ≫ SSet.ι₁ := rfl
  rw [cylinder, ← transpose_precomp, ← Category.assoc, e, Category.assoc, map]

/-- Initial evaluation throughout the homotopy. -/
theorem cylinder_start : cylinder H ≫ start Y = start X ▷ Δ[1] ≫ H := by
  have e : SSet.ι₀ ≫ sweep X = start X ▷ Δ[1] := rfl
  rw [cylinder, transpose_start, ← Category.assoc, e]

/-- Final evaluation throughout the homotopy. -/
theorem cylinder_finish : cylinder H ≫ finish Y = finish X ▷ Δ[1] ≫ H := by
  have e : SSet.ι₁ ≫ sweep X = finish X ▷ Δ[1] := rfl
  rw [cylinder, transpose_finish, ← Category.assoc, e]

/-- Pointwise application of a homotopy preserves constant paths. -/
theorem constant_cylinder : constant X ▷ Δ[1] ≫ cylinder H = H ≫ constant Y := by
  rw [cylinder, ← transpose_precomp, ← Category.assoc, constant_sweep, constant,
    ← transpose_precomp]
  rfl

end EtaleHomotopy.SimplicialPath

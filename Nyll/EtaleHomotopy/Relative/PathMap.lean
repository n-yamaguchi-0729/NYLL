/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.PathObject

/-!
# Functoriality of simplicial paths

The constant path map and both evaluations are natural. A deformation
to the constant initial segment fixes the initial endpoint throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialPath

variable {X Y Z : SSet.{u}}

/-- Maps into a path object are determined by their evaluations. -/
theorem hom_ext {a b : X ⟶ paths Y} (h : a ▷ Δ[1] ≫ eval Y = b ▷ Δ[1] ≫ eval Y) :
    a = b := by
  have e := congrArg transpose h
  rw [transpose_precomp, transpose_precomp, eval, Equiv.apply_symm_apply,
    Category.comp_id, Category.comp_id] at e
  exact e

/-- Applying a simplicial map to a path. -/
def map (f : X ⟶ Y) : paths X ⟶ paths Y := transpose (eval X ≫ f)

/-- Applying a map commutes with evaluation. -/
@[reassoc]
theorem map_eval (f : X ⟶ Y) : map f ▷ Δ[1] ≫ eval Y = eval X ≫ f :=
  transpose_eval _

/-- Simplicial paths preserve identities. -/
theorem map_id (X : SSet.{u}) : map (𝟙 X) = 𝟙 _ := by
  rw [map, Category.comp_id, eval, Equiv.apply_symm_apply]

/-- Simplicial paths preserve composition. -/
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g := by
  apply hom_ext
  rw [comp_whiskerRight, Category.assoc, map_eval, map_eval, map_eval_assoc]

/-- Naturality at the initial endpoint. -/
@[reassoc]
theorem map_start (f : X ⟶ Y) : map f ≫ start Y = start X ≫ f := by
  rw [map, transpose_start, start, Category.assoc]

/-- Naturality at the final endpoint. -/
@[reassoc]
theorem map_finish (f : X ⟶ Y) : map f ≫ finish Y = finish X ≫ f := by
  rw [map, transpose_finish, finish, Category.assoc]

/-- Constant paths are preserved. -/
@[reassoc]
theorem constant_map (f : X ⟶ Y) : constant X ≫ map f = f ≫ constant Y := by
  apply hom_ext
  rw [comp_whiskerRight, Category.assoc, map_eval, ← Category.assoc, constant,
    transpose_eval, comp_whiskerRight, Category.assoc, constant, transpose_eval]
  rfl

/-- The time truncation used in the deformation fixes time zero. -/
theorem zero_truncate (X : SSet.{u}) :
    SSet.ι₀ ≫ truncate X = fst X Δ[1] ≫ SSet.ι₀ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext (d := n.unop.len) _ _ fun i ↦ ?_)
  exact min_eq_right (Fin.zero_le _)

/-- The path deformation preserves the initial endpoint. -/
theorem contract_start (Y : SSet.{u}) :
    (contract Y).h ≫ start Y = fst _ _ ≫ start Y := by
  change transpose (truncate (paths Y) ≫ eval Y) ≫ start Y = _
  rw [transpose_start, ← Category.assoc, zero_truncate, Category.assoc]
  rfl

end EtaleHomotopy.SimplicialPath

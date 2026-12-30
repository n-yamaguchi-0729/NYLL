/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Strict

/-!
# Equality after refinement

A pro-morphism is independent of choices that become equal after
refinement. The refinement may be chosen separately for every target
stage. This is the equality relation on strict maps of Friedlander,
*Étale Homotopy of Simplicial Schemes*, p. 36.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

/-- Equality of the pro-morphisms associated to two strict maps is
equivalent to eventual agreement at every stage. -/
theorem Strict.toHom_eq_iff {X : Pro.{w, t} C} {Y : Pro.{w', t'} C}
    (f g : Strict X Y) : f.toHom = g.toHom ↔
      ∀ j, ∃ (k : X.I) (a : k ⟶ f.index.obj j) (b : k ⟶ g.index.obj j),
        X.diagram.map a ≫ f.map.app j = X.diagram.map b ≫ g.map.app j := by
  constructor
  · intro h j
    exact X.stage_eq_iff.mp (congrArg (fun q : X.Hom Y ↦ q.app j) h)
  · exact fun h ↦ Hom.ext fun j ↦ X.stage_eq_iff.mpr (h j)

variable {X Y : Pro.{w, t} C} {a b : Y.I ⥤ X.I}
  {φ : a ⋙ X.diagram ⟶ Y.diagram} {ψ : b ⋙ X.diagram ⟶ Y.diagram}

/-- Strict maps that agree on common refinements induce equal arrows. -/
theorem strict_eq_of_refinement
    (h : ∀ j, ∃ (k : X.I) (u : k ⟶ a.obj j) (v : k ⟶ b.obj j),
      X.diagram.map u ≫ φ.app j = X.diagram.map v ≫ ψ.app j) :
    (strict a φ : X ⟶ Y) = strict b ψ :=
  (Strict.toHom_eq_iff (Strict.mk a φ) (Strict.mk b ψ)).mpr h

/-- In particular a comparison of index functors which intertwines the
two maps of diagrams suffices. -/
theorem strict_eq_of_comparison (α : a ⟶ b)
    (h : ∀ j, φ.app j = X.diagram.map (α.app j) ≫ ψ.app j) :
    (strict a φ : X ⟶ Y) = strict b ψ := by
  refine strict_eq_of_refinement fun j ↦ ⟨a.obj j, 𝟙 _, α.app j, ?_⟩
  rw [X.diagram.map_id, Category.id_comp, h]

end EtaleHomotopy.Pro

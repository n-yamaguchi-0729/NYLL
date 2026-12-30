/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Category

/-!
# Diagonals for an isomorphism of pro-objects

Represent an inverse by a map from a finer target stage to the source
stage of a specified representative. We make the target triangle commute
strictly and record the source triangle in the colimit.
-/

@[expose] public section

open CategoryTheory

universe w t u v

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {X Y : Pro.{w, t} C}

theorem exists_inverse_stage (f : X ⟶ Y) [IsIso f] {i : X.I} {j : Y.I}
    {a : X.diagram.obj i ⟶ Y.diagram.obj j} (h : X.stage i a = f.app j) :
    ∃ (k : Y.I) (v : k ⟶ j) (d : Y.diagram.obj k ⟶ X.diagram.obj i),
      d ≫ a = Y.diagram.map v ∧ f.pull (Y.stage k d) = X.stage i (𝟙 _) := by
  obtain ⟨l, b, hb⟩ := (inv f).exists_stage i
  have ht : Y.stage l (b ≫ a) = Y.stage j (𝟙 _) := by
    rw [← post_stage, hb, ← Hom.pull_stage, h, ← comp_app, IsIso.inv_hom_id, id_app]
  obtain ⟨k, u, v, e⟩ := Y.stage_eq_iff.mp ht
  refine ⟨k, v, Y.diagram.map u ≫ b, ?_, ?_⟩
  · rw [Category.assoc, e, Category.comp_id]
  · rw [stage_refine, hb, ← comp_app, IsIso.hom_inv_id, id_app]

end EtaleHomotopy.Pro

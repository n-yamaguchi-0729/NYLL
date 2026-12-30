/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Components

/-!
# Representatives commuting with the map to the base

A representative of each component can be chosen so that its triangle
to the common base commutes on the nose after refinement.
-/

@[expose] public section

open CategoryTheory

universe w t v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C}

variable {X Y : Pro.{w, t} C} {i : X.I} {j : Y.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S}

/-- Choose a representative at a stage over the base, using any
specified refinement of the target. -/
theorem exists_over_stage (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a) (v : Over j) :
    ∃ (u : Over i) (l : (overStage X a).diagram.obj u ⟶ (overStage Y b).diagram.obj v),
      X.stage u.left l.left = f.app v.left := by
  obtain ⟨u, l, hl⟩ := (restrict f h).exists_stage v
  refine ⟨u, l, ?_⟩
  have he := restrict_app_forget f h v
  rw [← hl, mapTo_stage] at he
  have he' := congrArg (X.reindexHom (Over.forget i)).pull he
  erw [← Hom.comp_pull, reindexHom_inv, Hom.id_pull] at he'
  exact (congrArg (X.stage (Over.left u)) (Category.id_comp l.left)).symm.trans he'

end EtaleHomotopy.Pro.Slice

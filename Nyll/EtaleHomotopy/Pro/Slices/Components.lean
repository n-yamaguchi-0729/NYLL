/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Restriction

/-!
# Components of restrictions to a slice

A commuting triangle with a representative of a component of the
original pro-morphism represents the corresponding component after
restriction.
-/

@[expose] public section

open CategoryTheory

universe w t v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C}

variable {X Y : Pro.{w, t} C} {i : X.I} {j : Y.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S}

/-- A class represented at a refinement is unchanged when passed to the slice. -/
theorem reindexInv_pull_refinement {T : C} (u : Over i) (l : X.diagram.obj u.left ⟶ T) :
    (X.reindexInv (Over.forget i)).pull (X.stage u.left l) =
      (X.reindex (Over.forget i)).stage u l := by
  let x := (X.reindex (Over.forget i)).stage u l
  have h : (X.reindexHom (Over.forget i)).pull x = X.stage u.left l :=
    congrArg (X.stage u.left) (Category.id_comp l)
  rw [← h, ← Hom.comp_pull, reindexInv_hom, Hom.id_pull]

variable (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a)

/-- On a target stage of the slice, restriction gives the original
component pulled back to the source slice. -/
theorem restrict_app_forget (v : Over j) :
    mapTo (Over.forget S) (overStage X a) ((restrict f h).app v) =
      (X.reindexInv (Over.forget i)).pull (f.app v.left) := by
  erw [← map_map_app, map_restrict]
  exact Y.comp_reindexHom_app (Over.forget j) _ v

/-- A triangle over the base representing a component of the original
map also represents that component of the restricted map. -/
theorem restrict_app {u : Over i} {v : Over j}
    (l : (overStage X a).diagram.obj u ⟶ (overStage Y b).diagram.obj v)
    (hl : X.stage u.left l.left = f.app v.left) :
    (restrict f h).app v = (overStage X a).stage u l := by
  apply mapTo_injective
  erw [restrict_app_forget, ← hl, reindexInv_pull_refinement]
  rfl

end EtaleHomotopy.Pro.Slice

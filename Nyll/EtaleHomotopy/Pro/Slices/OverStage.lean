/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Lift
public import Nyll.EtaleHomotopy.Pro.Slice

/-!
# Presenting a pro-object over a fixed base

A stage map to a base object induces a whole diagram over that base by
restriction to the cofinal collection of refinements of the stage.
-/

@[expose] public section

open CategoryTheory

universe w t v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C}

variable (X : Pro.{w, t} C) {i : X.I} (a : X.diagram.obj i ⟶ S)

/-- All refinements of a stage, regarded as objects over a fixed base. -/
def overStage : Pro.{max w t, t} (Over S) :=
  of (Over.post X.diagram ⋙ Over.map a)

/-- Forgetting the base recovers the cofinal subsystem of refinements. -/
theorem underlying_overStage :
    underlying (overStage X a) = X.reindex (Over.forget i) := rfl

/-- The underlying map to the base represents the given class. -/
theorem reindexHom_pull_structureClass :
    (X.reindexHom (Over.forget i)).pull (structureClass (overStage X a)) = X.stage i a := by
  rw [structureClass_eq (overStage X a) (Over.mk (𝟙 i))]
  change X.stage i (𝟙 _ ≫ X.diagram.map (𝟙 i) ≫ a) = _
  rw [X.diagram.map_id, Category.id_comp, Category.id_comp]

/-- Pulling back the original class to the subsystem gives its structure map. -/
theorem reindexInv_pull_stage :
    (X.reindexInv (Over.forget i)).pull (X.stage i a) = structureClass (overStage X a) := by
  erw [← reindexHom_pull_structureClass, ← Hom.comp_pull, reindexInv_hom, Hom.id_pull]

end EtaleHomotopy.Pro.Slice

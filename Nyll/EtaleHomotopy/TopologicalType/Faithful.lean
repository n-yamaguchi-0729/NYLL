/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Map

/-!
# Faithfulness of the functor on pro-objects

A faithful functor remains faithful on inverse systems: equality of its images
is witnessed at a common refinement, where faithfulness can be applied.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t v u v' u'

namespace EtaleHomotopy

namespace Pro

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  (F : C ⥤ D) [F.Faithful]

/-- Forgetting structure through a faithful functor detects equality of stage classes. -/
theorem mapTo_injective (X : Pro.{w, t} C) (T : C) :
    Function.Injective (mapTo F X (T := T)) := by
  intro x y e
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  obtain ⟨j, g, rfl⟩ := X.exists_stage y
  rw [mapTo_stage, mapTo_stage] at e
  obtain ⟨k, a, b, h⟩ := (mapObj F X).stage_eq_iff.mp e
  refine X.stage_eq_iff.mpr ⟨k, a, b, F.map_injective ?_⟩
  rw [F.map_comp, F.map_comp]
  exact h

instance map_faithful : (map.{w, t} F).Faithful where
  map_injective {X Y} f g e := by
    apply hom_ext
    intro j
    exact mapTo_injective F X (Y.diagram.obj j)
      (congrArg (fun a : (map F).obj X ⟶ (map F).obj Y => a.app j) e)

end Pro

end EtaleHomotopy

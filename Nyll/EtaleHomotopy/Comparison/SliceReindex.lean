/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Reindexing a colimit over the slice at a stage

If a functor between cofiltered categories induces an isomorphism on
the colimit of a diagram, the same holds for its restriction to the
slices at a stage and its image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy.Comparison

variable {I J : Type u} [SmallCategory I] [SmallCategory J]
  {C : Type*} [Category* C] [HasColimitsOfSize.{u, u} C] (F : I ⥤ J)

theorem isIso_pre_of_iso {D E : J ⥤ C} (e : D ≅ E)
    (h : IsIso (colimit.pre E F)) : IsIso (colimit.pre D F) := by
  have : IsIso (colimit.pre D F ≫ colim.map e.hom) := by
    rw [colimit.pre_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (colim.map e.hom)

variable (U : I) (D : Jᵒᵖ ⥤ C)

/-- Restricting the colimit comparison to the two slices is compatible
with forgetting the maps to the fixed stage. -/
theorem pre_over_comp :
    colimit.pre ((Over.forget (F.obj U)).op ⋙ D) (Over.post (X := U) F).op ≫
      colimit.pre D (Over.forget (F.obj U)).op =
    colimit.pre (F.op ⋙ D) (Over.forget U).op ≫ colimit.pre D F.op := by
  apply colimit.hom_ext
  intro V
  rw [colimit.ι_pre_assoc, colimit.ι_pre]
  exact ((colimit.ι_pre_assoc (F.op ⋙ D) (Over.forget U).op V (colimit.pre D F.op)).trans
    (colimit.ι_pre D F.op ((Over.forget U).op.obj V))).symm

/-- Transfer a colimit isomorphism to the slice at a fixed stage. -/
theorem isIso_pre_over [IsCofiltered I] [IsCofiltered J] (h : IsIso (colimit.pre D F.op)) :
    IsIso (colimit.pre ((Over.forget (F.obj U)).op ⋙ D) (Over.post (X := U) F).op) := by
  have : IsIso (colimit.pre ((Over.forget (F.obj U)).op ⋙ D) (Over.post (X := U) F).op ≫
      colimit.pre D (Over.forget (F.obj U)).op) := by
    rw [pre_over_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (colimit.pre D (Over.forget (F.obj U)).op)

end EtaleHomotopy.Comparison

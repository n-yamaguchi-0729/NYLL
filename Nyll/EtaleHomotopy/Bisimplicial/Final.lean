/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Operators
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Finality of the diagonal of the opposite simplex category

A pair of simplices of the same dimension admits a common vertex.
The edge from the pair of initial vertices to this vertex completes
a zigzag to a fixed object in the comma category.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

namespace EtaleHomotopy.Bisimplicial

variable (j : Index)

private abbrev origin : StructuredArrow j (Functor.diag SimplexCategoryᵒᵖ) :=
  StructuredArrow.mk (Y := op ⦋0⦌)
    ((SimplexCategory.const ⦋0⦌ j.1.unop 0).op, (SimplexCategory.const ⦋0⦌ j.2.unop 0).op)

private theorem to_origin (A : StructuredArrow j (Functor.diag SimplexCategoryᵒᵖ)) :
    Zigzag A (origin j) := by
  let v := (SimplexCategory.const ⦋0⦌ A.right.unop 0).op
  let B : StructuredArrow j (Functor.diag SimplexCategoryᵒᵖ) :=
    StructuredArrow.mk (Y := op ⦋0⦌) (A.hom ≫ (Functor.diag _).map v)
  let i := A.hom.1.unop 0
  let k := A.hom.2.unop 0
  let E : StructuredArrow j (Functor.diag SimplexCategoryᵒᵖ) :=
    StructuredArrow.mk (Y := op ⦋1⦌)
      ((SimplexCategory.mkOfLe 0 i (Fin.zero_le _)).op,
        (SimplexCategory.mkOfLe 0 k (Fin.zero_le _)).op)
  have ab : A ⟶ B := StructuredArrow.homMk v rfl
  have eb : E ⟶ B := by
    refine StructuredArrow.homMk (SimplexCategory.δ 0).op (Prod.ext ?_ ?_)
    · apply Quiver.Hom.unop_inj
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · apply Quiver.Hom.unop_inj
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  have eo : E ⟶ origin j := by
    refine StructuredArrow.homMk (SimplexCategory.δ 1).op (Prod.ext ?_ ?_)
    · apply Quiver.Hom.unop_inj
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
    · apply Quiver.Hom.unop_inj
      exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  exact ((Zigzag.of_hom ab).trans (Zigzag.of_inv eb)).trans (Zigzag.of_hom eo)

/-- Joint restriction to equal simplicial indices is final. -/
theorem diagonal_final : (Functor.diag SimplexCategoryᵒᵖ).Final where
  out j := by
    have : Nonempty (StructuredArrow j (Functor.diag SimplexCategoryᵒᵖ)) := ⟨origin j⟩
    exact zigzag_isConnected fun A B ↦ (to_origin j A).trans (to_origin j B).symm

end EtaleHomotopy.Bisimplicial

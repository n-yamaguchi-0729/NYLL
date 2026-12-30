/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Whole
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Compatible sections on the whole zero-simplices

For any presheaf, a section on the whole zero-simplices whose two
restrictions to the whole one-simplices agree extends canonically to a
compatible family of sections over all étale opens. The construction
works for cones with values in an arbitrary category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite EtaleOpen
open scoped Simplicial

variable {X : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]

/-- The two cofaces on sections of the whole zero-simplices. -/
abbrev coface (F : (EtaleOpen X)ᵒᵖ ⥤ C) (i : Fin 2) :
    F.obj (op ((whole X).obj (op ⦋0⦌))) ⟶ F.obj (op ((whole X).obj (op ⦋1⦌))) :=
  F.map (face X i).op

namespace Sections

variable (F : (EtaleOpen X)ᵒᵖ ⥤ C) (s : Fork (coface F 0) (coface F 1))

private theorem agree_of_le (U : EtaleOpen X) (i j : ⦋0⦌ ⟶ U.level.unop)
    (h : i.toOrderHom 0 ≤ j.toOrderHom 0) :
    s.ι ≫ F.map (U.toWhole i.op).op = s.ι ≫ F.map (U.toWhole j.op).op := by
  let e : ⦋1⦌ ⟶ U.level.unop :=
    SimplexCategory.mkOfLe (n := U.level.unop.len) (i.toOrderHom 0) (j.toOrderHom 0) h
  have hi : SimplexCategory.δ 1 ≫ e = i := SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hj : SimplexCategory.δ 0 ≫ e = j := SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hw (k : Fin 2) : coface F k ≫ F.map (U.toWhole e.op).op =
      F.map (U.toWhole (SimplexCategory.δ k ≫ e).op).op := by
    rw [coface, face, ← Functor.map_comp, ← op_comp, toWhole_map, op_comp]
  have hs := congrArg (· ≫ F.map (U.toWhole e.op).op) s.condition.symm
  rw [Category.assoc, Category.assoc, hw, hw, hi, hj] at hs
  exact hs

/-- The restriction of compatible zero-dimensional data to any open is
independent of the chosen vertex of its simplex. -/
theorem agree (U : EtaleOpen X) (i j : ⦋0⦌ ⟶ U.level.unop) :
    s.ι ≫ F.map (U.toWhole i.op).op = s.ι ≫ F.map (U.toWhole j.op).op := by
  rcases le_total (i.toOrderHom 0) (j.toOrderHom 0) with h | h
  · exact agree_of_le F s U i j h
  · exact (agree_of_le F s U j i h).symm

/-- The cone determined by compatible sections on the whole zero-simplices. -/
def cone : Cone F where
  pt := s.pt
  π :=
    { app U := s.ι ≫ F.map (U.unop.toWhole (⦋0⦌.const _ 0).op).op
      naturality := by
        intro U V f
        let i := ⦋0⦌.const U.unop.level.unop 0
        let j := ⦋0⦌.const V.unop.level.unop 0
        change 𝟙 s.pt ≫ s.ι ≫ F.map (V.unop.toWhole j.op).op =
          (s.ι ≫ F.map (U.unop.toWhole i.op).op) ≫ F.map f.unop.op
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp, ← op_comp, comp_toWhole]
        exact agree F s V.unop j (f.unop.base ≫ i.op).unop }

/-- On the whole zero-simplices the constructed cone recovers the given section. -/
theorem cone_π_zero :
    (cone F s).π.app (op ((whole X).obj (op ⦋0⦌))) = s.ι := by
  let U := (whole X).obj (op ⦋0⦌)
  have he : U.toWhole (⦋0⦌.const U.level.unop 0).op = 𝟙 U := by
    have h : (⦋0⦌.const U.level.unop 0).op = EtaleOpen.Hom.base (𝟙 U) :=
      congrArg Quiver.Hom.op (SimplexCategory.Hom.ext_zero_left _ (𝟙 ⦋0⦌) rfl)
    rw [h, toWhole_eq]
  change s.ι ≫ F.map (U.toWhole (⦋0⦌.const _ 0).op).op = _
  rw [he, op_id, F.map_id, Category.comp_id]

end Sections

end EtaleHomotopy

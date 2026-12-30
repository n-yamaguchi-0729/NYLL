/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.ObstructionComparison

/-!
# Solving a lifting problem on refinements

A solution on one source stage lifts to a target solution whose restriction
agrees with the given one at a further source refinement. The comparison
map between stages represents the prescribed component of the pro-map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t v u s r r'

namespace EtaleHomotopy.Pro.Slice.Obstruction

variable {C : Type u} [Category.{v} C] {S : C} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  {B : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r'}} {F : (Over S)ᵒᵖ ⥤ Type s}
  (D : Obstruction A B F) {P Q : Pro.{w, t} C} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S}
  (f : P ⟶ Q) (h : f.pull (Q.stage j c) = P.stage i b)

include D in
/-- Realize the extension of a solution on concrete stages. -/
theorem exists_stage_solution
    (ha : Function.Surjective (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h))
    (hb : Function.Injective (pullback (B ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h))
    (R : Over i) (x : F.obj (op ((overStage P b).diagram.obj R))) :
    ∃ (V : Over j) (y : F.obj (op ((overStage Q c).diagram.obj V)))
      (U : Over i) (r : U ⟶ R)
      (l : (overStage P b).diagram.obj U ⟶ (overStage Q c).diagram.obj V),
      P.stage U.left l.left = f.app V.left ∧
        F.map l.op y = F.map ((overStage P b).diagram.map r).op x := by
  obtain ⟨z, hz⟩ := D.surjective_pullback f h ha hb (elementAt F (overStage P b) R x)
  obtain ⟨V, y, rfl⟩ := exists_elementAt F (overStage Q c) z
  obtain ⟨W, t, ht⟩ := exists_over_stage f h V
  obtain ⟨U, p, r, e⟩ := (elementAt_eq_iff F (overStage P b) (F.map t.op y) x).mp
    ((pullback_elementAt f h t ht F y).symm.trans hz)
  refine ⟨V, y, U, r, (overStage P b).diagram.map p ≫ t, ?_, ?_⟩
  · exact (P.stage_refine p.left t.left).trans ht
  · exact (ConcreteCategory.congr_hom
      (F.map_comp t.op ((overStage P b).diagram.map p).op) y).trans e

end EtaleHomotopy.Pro.Slice.Obstruction

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.ObstructionAction

/-!
# Pulling back obstruction classes

Solvability over a pro-object is equivalent to vanishing of the obstruction
in the continuous group. The obstruction and the relation of translation
are both preserved by arbitrary pro-maps over the chosen base.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s r r'

namespace EtaleHomotopy.Pro.Slice.Obstruction

variable {C : Type u} [Category.{v} C] {S : C} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  {B : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r'}} {F : (Over S)ᵒᵖ ⥤ Type s}
  (D : Obstruction A B F) (P : Pro.{w, t} C) {i : P.I} (b : P.diagram.obj i ⟶ S)

/-- The continuous obstruction class is represented by the obstruction
at the chosen stage of the map to the base. -/
def obstructionClass : Fiber.group P b B :=
  groupAt P b B (Over.mk (𝟙 i)) (D.obstruction _)

theorem obstructionClass_eq (k : Over i) :
    D.obstructionClass P b = groupAt P b B k (D.obstruction _) := by
  let l : k ⟶ Over.mk (𝟙 i) := Over.homMk k.hom (Category.comp_id _)
  exact (groupAt_refine P b B l (D.obstruction _)).symm.trans
    (congrArg (groupAt P b B k) (D.obstruction_map _))

/-- The obstruction vanishes exactly when some refinement admits a solution. -/
theorem nonempty_solutions_iff :
    Nonempty (solutions P b F) ↔ D.obstructionClass P b = 0 := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨k, v, _⟩ := exists_elementAt F (overStage P b) x
    exact (D.obstructionClass_eq P b k).trans
      ((congrArg (groupAt P b B k) ((D.nonempty_iff _).mp ⟨v⟩)).trans (groupAt_zero P b B k))
  · intro h
    let j := Over.mk (𝟙 i)
    obtain ⟨k, l, e⟩ := exists_refine_of_groupAt_eq P b B
      (h.trans (groupAt_zero P b B j).symm)
    have hk : D.obstruction ((overStage P b).diagram.obj k) = 0 :=
      (D.obstruction_map ((overStage P b).diagram.map l)).symm.trans
        (e.trans (map_zero (B.map ((overStage P b).diagram.map l).op).hom))
    obtain ⟨x⟩ := (D.nonempty_iff _).mpr hk
    exact ⟨elementAt F (overStage P b) k x⟩

variable {P b} {Q : Pro.{w, t} C} {j : Q.I} {c : Q.diagram.obj j ⟶ S}
  (f : P ⟶ Q) (h : f.pull (Q.stage j c) = P.stage i b)
  {U : Over i} {V : Over j}
  (l : (overStage P b).diagram.obj U ⟶ (overStage Q c).diagram.obj V)
  (hl : P.stage U.left l.left = f.app V.left)

include hl in
theorem pullback_elementAt (F : (Over S)ᵒᵖ ⥤ Type s)
    (x : F.obj (op ((overStage Q c).diagram.obj V))) :
    pullback (F ⋙ uliftFunctor.{max w t}) f h (elementAt F (overStage Q c) V x) =
      elementAt F (overStage P b) U (F.map l.op x) :=
  congrArg (fun g : (F ⋙ uliftFunctor.{max w t}).obj (op ((overStage Q c).diagram.obj V)) ⟶
      solutions P b F ↦ g (ULift.up x)) (ι_pullback (F ⋙ uliftFunctor.{max w t}) f h l hl)

include hl in
theorem pullback_groupAt (A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r})
    (a : A.obj (op ((overStage Q c).diagram.obj V))) :
    pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h (groupAt Q c A V a) =
      groupAt P b A U (A.map l.op a) :=
  Fiber.pullback_ι f h l hl A (ULift.up a)

theorem pullback_obstructionClass :
    pullback (B ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h (D.obstructionClass Q c) =
      D.obstructionClass P b := by
  obtain ⟨U, l, hl⟩ := exists_over_stage f h (Over.mk (𝟙 j))
  exact (pullback_groupAt f h l hl B (D.obstruction _)).trans
    ((congrArg (groupAt P b B U) (D.obstruction_map l)).trans (D.obstructionClass_eq P b U).symm)

variable {D}

/-- Pullback preserves the translation relating two solutions. -/
theorem Translates.pull {a : Fiber.group Q c A} {x y : solutions Q c F}
    (p : D.Translates Q c a x y) :
    D.Translates P b (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h a)
      (pullback (F ⋙ uliftFunctor.{max w t}) f h x)
      (pullback (F ⋙ uliftFunctor.{max w t}) f h y) := by
  obtain ⟨V, g, u, rfl, rfl, rfl⟩ := p
  obtain ⟨U, l, hl⟩ := exists_over_stage f h V
  refine ⟨U, _, _, (pullback_groupAt f h l hl A g).symm, (pullback_elementAt f h l hl F u).symm, ?_⟩
  exact (congrArg (elementAt F (overStage P b) U) (D.translate_map l g u).symm).trans
    (pullback_elementAt f h l hl F (D.translate _ g u)).symm

end EtaleHomotopy.Pro.Slice.Obstruction

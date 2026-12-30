/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Obstruction

/-!
# Translation of solutions over pro-objects

Two classes can be compared on a common refinement. Translation there
gives the graph of a simply transitive action on the colimit, independent
of all choices of representatives.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s r r'

namespace EtaleHomotopy.Pro.Slice.Obstruction

variable {C : Type u} [Category.{v} C] {S : C} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  {B : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r'}} {F : (Over S)ᵒᵖ ⥤ Type s}
  (D : Obstruction A B F) (P : Pro.{w, t} C) {i : P.I} (b : P.diagram.obj i ⟶ S)

/-- Translation by the group class `a` takes `x` to `y` at a common refinement. -/
def Translates (a : Fiber.group P b A) (x y : solutions P b F) : Prop :=
  ∃ (j : Over i) (g : A.obj (op ((overStage P b).diagram.obj j)))
    (u : F.obj (op ((overStage P b).diagram.obj j))),
      groupAt P b A j g = a ∧ elementAt F (overStage P b) j u = x ∧
        elementAt F (overStage P b) j (D.translate _ g u) = y

theorem translates_zero (x : solutions P b F) : D.Translates P b 0 x x := by
  obtain ⟨j, u, rfl⟩ := exists_elementAt F (overStage P b) x
  exact ⟨j, 0, u, groupAt_zero P b A j, rfl,
    congrArg (elementAt F (overStage P b) j) (D.translate_zero _ _)⟩

theorem exists_translate (a : Fiber.group P b A) (x : solutions P b F) :
    ∃ y, D.Translates P b a x y := by
  obtain ⟨j, g, rfl⟩ := exists_groupAt P b A a
  obtain ⟨k, u, rfl⟩ := exists_elementAt F (overStage P b) x
  let l := IsCofiltered.min j k
  let p : l ⟶ j := IsCofiltered.minToLeft j k
  let q : l ⟶ k := IsCofiltered.minToRight j k
  exact ⟨_, l, _, _, groupAt_refine P b A p g, elementAt_refine F (overStage P b) q u, rfl⟩

theorem exists_difference (x y : solutions P b F) :
    ∃ a, D.Translates P b a x y := by
  obtain ⟨j, u, rfl⟩ := exists_elementAt F (overStage P b) x
  obtain ⟨k, v, rfl⟩ := exists_elementAt F (overStage P b) y
  let l := IsCofiltered.min j k
  let p : l ⟶ j := IsCofiltered.minToLeft j k
  let q : l ⟶ k := IsCofiltered.minToRight j k
  let R := (overStage P b).diagram
  obtain ⟨a, ha⟩ := (D.translate_bijective (R.obj l) (F.map (R.map p).op u)).surjective
    (F.map (R.map q).op v)
  exact ⟨_, l, a, _, rfl, elementAt_refine F (overStage P b) p u,
    (congrArg (elementAt F (overStage P b) l) ha).trans (elementAt_refine F (overStage P b) q v)⟩

private theorem translate_at_eq_iff (j : Over i)
    (a a' : A.obj (op ((overStage P b).diagram.obj j)))
    (u : F.obj (op ((overStage P b).diagram.obj j))) :
    elementAt F (overStage P b) j (D.translate _ a u) =
        elementAt F (overStage P b) j (D.translate _ a' u) ↔
      groupAt P b A j a = groupAt P b A j a' := by
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := exists_refine_of_elementAt_eq P b F h
    rw [D.translate_map, D.translate_map] at e
    exact (groupAt_refine P b A l a).symm.trans
      ((congrArg (groupAt P b A k) ((D.translate_bijective _ _).injective e)).trans
        (groupAt_refine P b A l a'))
  · intro h
    obtain ⟨k, l, e⟩ := exists_refine_of_groupAt_eq P b A h
    refine (elementAt_refine F (overStage P b) l _).symm.trans
      ((congrArg (elementAt F (overStage P b) k) ?_).trans
        (elementAt_refine F (overStage P b) l _))
    erw [D.translate_map, D.translate_map, e]

variable {D P b}

/-- Translation is single-valued and the translating class is unique. -/
theorem Translates.eq_iff {a a' : Fiber.group P b A} {x y z : solutions P b F}
    (p : D.Translates P b a x y) (q : D.Translates P b a' x z) :
    y = z ↔ a = a' := by
  obtain ⟨j, g, u, rfl, rfl, rfl⟩ := p
  obtain ⟨k, d, v, rfl, hv, rfl⟩ := q
  obtain ⟨m, l, r, he⟩ := (elementAt_eq_iff F (overStage P b) u v).mp hv.symm
  rw [← groupAt_refine P b A l g, ← groupAt_refine P b A r d]
  erw [← elementAt_refine F (overStage P b) l (D.translate _ g u),
    ← elementAt_refine F (overStage P b) r (D.translate _ d v), D.translate_map,
    D.translate_map, he]
  exact translate_at_eq_iff D P b m _ _ _

end EtaleHomotopy.Pro.Slice.Obstruction

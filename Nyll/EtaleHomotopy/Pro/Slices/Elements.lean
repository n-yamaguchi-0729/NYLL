/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.NaturalTransformation
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Elements in a continuous extension to pro-objects

Element formulas for a presheaf of sets, allowing a larger universe for
the indexing category. In particular these formulas describe the base
of a fiber after passage to the filtered colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type s)

/-- Continuous extension of a set-valued presheaf with the requisite universe lift. -/
abbrev extendSet : (Pro.{w, t} C)ᵒᵖ ⥤ Type (max w s) :=
  extend (F ⋙ uliftFunctor.{w})

variable (P : Pro.{w, t} C)

/-- Element of a continuous extension specified at a single stage. -/
def elementAt (i : P.I) (x : F.obj (op (P.diagram.obj i))) : (extendSet F).obj (op P) :=
  extendι (F ⋙ uliftFunctor.{w}) P i (ULift.up x)

theorem exists_elementAt (x : (extendSet F).obj (op P)) :
    ∃ i v, elementAt F P i v = x := by
  let D := P.diagram.op ⋙ F ⋙ uliftFunctor.{w}
  obtain ⟨i, v, h⟩ := Types.jointly_surjective D (colimit.isColimit _) x
  exact ⟨i.unop, ULift.down v, h⟩

theorem elementAt_eq_iff {i j : P.I} (x : F.obj (op (P.diagram.obj i)))
    (y : F.obj (op (P.diagram.obj j))) :
    elementAt F P i x = elementAt F P j y ↔ ∃ (k : P.I) (l : k ⟶ i) (r : k ⟶ j),
      F.map (P.diagram.map l).op x = F.map (P.diagram.map r).op y := by
  refine (Types.FilteredColimit.colimit_eq_iff (P.diagram.op ⋙ F ⋙ uliftFunctor.{w})
    (i := op i) (j := op j) (xi := ULift.up x) (xj := ULift.up y)).trans ?_
  constructor
  · rintro ⟨k, l, r, h⟩
    exact ⟨k.unop, l.unop, r.unop, congrArg ULift.down h⟩
  · rintro ⟨k, l, r, h⟩
    exact ⟨op k, l.op, r.op, congrArg ULift.up h⟩

theorem elementAt_refine {i j : P.I} (l : i ⟶ j) (x : F.obj (op (P.diagram.obj j))) :
    elementAt F P i (F.map (P.diagram.map l).op x) = elementAt F P j x := by
  let D := P.diagram.op ⋙ F ⋙ uliftFunctor.{w}
  exact congrArg (fun g : D.obj (op j) ⟶ colimit D ↦ g (ULift.up x)) (colimit.w D l.op)

theorem extendSet_map_elementAt {Q : Pro.{w, t} C} (f : P ⟶ Q) {i : P.I} {j : Q.I}
    {l : P.diagram.obj i ⟶ Q.diagram.obj j} (h : P.stage i l = f.app j)
    (x : F.obj (op (Q.diagram.obj j))) :
    (extendSet F).map f.op (elementAt F Q j x) = elementAt F P i (F.map l.op x) := by
  let H := F ⋙ uliftFunctor.{w}
  exact congrArg (fun k : H.obj (op (Q.diagram.obj j)) ⟶ extendObj H P ↦ k (ULift.up x))
    ((extendι_map H f j).trans (congrArg (extendClass H P) h.symm))

variable {F} {G : Cᵒᵖ ⥤ Type s}

/-- Extend a natural transformation of presheaves of sets. -/
def extendSetMap (e : F ⟶ G) : extendSet.{w, t} F ⟶ extendSet G :=
  extendNatTrans (Functor.whiskerRight e uliftFunctor.{w})

theorem extendSetMap_elementAt (e : F ⟶ G) (i : P.I) (x : F.obj (op (P.diagram.obj i))) :
    (extendSetMap e).app (op P) (elementAt F P i x) =
      elementAt G P i (e.app (op (P.diagram.obj i)) x) := by
  let H := F ⋙ uliftFunctor.{w}
  exact congrArg (fun k : H.obj (op (P.diagram.obj i)) ⟶ extendObj (G ⋙ uliftFunctor.{w}) P ↦
    k (ULift.up x)) (extendι_extendNatTrans (Functor.whiskerRight e uliftFunctor.{w}) P i)

end EtaleHomotopy.Pro

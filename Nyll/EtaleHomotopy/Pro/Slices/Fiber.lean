/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Elements
public import Nyll.EtaleHomotopy.Pro.Slices.Cohomology
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Presenting fibers of a presheaf map by abelian groups

Suppose a functor on a slice presents the fibers of a presheaf map
over restrictions of a fixed section. We compare its filtered colimit
with the corresponding fiber of the map of continuous extensions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s r

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C} {F G : Cᵒᵖ ⥤ Type s}

/-- The underlying sets of the groups on the slice are the fibers of
`e` over each pullback of the section `z`. -/
structure Fiber (e : F ⟶ G) (z : G.obj (op S)) (A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}) where
  /-- The group-to-class map over an object of the slice. -/
  inc (R : Over S) : A.obj (op R) → F.obj (op R.left)
  /-- The group-to-class map is injective. -/
  inj (R : Over S) : Function.Injective (inc R)
  /-- Its image lies over the pullback of the given section. -/
  app (R : Over S) (x : A.obj (op R)) :
    e.app (op R.left) (inc R x) = G.map R.hom.op z
  /-- Its image exhausts this fiber. -/
  surj (R : Over S) (x : F.obj (op R.left)) (h : e.app (op R.left) x = G.map R.hom.op z) :
    ∃ v, inc R v = x
  /-- Group homomorphisms over the slice act through the presheaf. -/
  naturality {R V : Over S} (l : R ⟶ V) (x : A.obj (op V)) :
    F.map l.left.op (inc V x) = inc R (A.map l.op x)

namespace Fiber

variable {e : F ⟶ G} {z : G.obj (op S)} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  (B : Fiber e z A) (P : Pro.{w, t} C) {i : P.I} (b : P.diagram.obj i ⟶ S)

/-- The diagram with a universe lift for the colimit. -/
abbrev diagram (A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}) :
    (Over i)ᵒᵖ ⥤ AddCommGrpCat.{max w t r} :=
  (overStage P b).diagram.op ⋙ A ⋙ AddCommGrpCat.uliftFunctor.{max w t}

/-- Class of an element at one refinement. -/
def atStage (j : Over i) (x : (diagram P b A).obj (op j)) : (extendSet F).obj (op P) :=
  elementAt F P j.left (B.inc ((overStage P b).diagram.obj j) x.down)

theorem atStage_map {j k : Over i} (l : j ⟶ k) (x : (diagram P b A).obj (op k)) :
    B.atStage P b j ((diagram P b A).map l.op x) = B.atStage P b k x := by
  unfold atStage
  refine Eq.trans ?_ (elementAt_refine F P l.left (B.inc ((overStage P b).diagram.obj k) x.down))
  exact congrArg (elementAt F P j.left) (B.naturality ((overStage P b).diagram.map l) x.down).symm

theorem atStage_app (j : Over i) (x : (diagram P b A).obj (op j)) :
    (extendSetMap e).app (op P) (B.atStage P b j x) = elementAt G P i (G.map b.op z) := by
  refine (extendSetMap_elementAt P e j.left (B.inc ((overStage P b).diagram.obj j) x.down)).trans ?_
  refine Eq.trans ?_ (elementAt_refine G P j.hom (G.map b.op z))
  apply congrArg (elementAt G P j.left)
  refine (B.app ((overStage P b).diagram.obj j) x.down).trans ?_
  change G.map (P.diagram.map j.hom ≫ b).op z = _
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem exists_atStage (x : (extendSet F).obj (op P))
    (h : (extendSetMap e).app (op P) x = elementAt G P i (G.map b.op z)) :
    ∃ j v, B.atStage P b j v = x := by
  obtain ⟨k, y, rfl⟩ := exists_elementAt F P x
  rw [extendSetMap_elementAt, elementAt_eq_iff] at h
  obtain ⟨j, l, r', hk⟩ := h
  let u : Over i := Over.mk r'
  have he : e.app (op (P.diagram.obj j)) (F.map (P.diagram.map l).op y) =
      G.map (P.diagram.map r' ≫ b).op z := by
    rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    exact (ConcreteCategory.congr_hom (e.naturality (P.diagram.map l).op) y).trans hk
  obtain ⟨v, hv⟩ := B.surj ((overStage P b).diagram.obj u) _ he
  exact ⟨u, ULift.up v, (congrArg (elementAt F P j) hv).trans (elementAt_refine F P l y)⟩

end Fiber

end EtaleHomotopy.Pro.Slice

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.FiberEmbedding
public import Nyll.EtaleHomotopy.Pro.Slices.Representatives
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Restricting a continuous bijection to the groups in a fiber

We require bijectivity on total classes and only injectivity on the
base. Compatibility is established on actual representatives of the
pro-map over the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s r

namespace EtaleHomotopy.Pro.Slice.Fiber

variable {C : Type u} [Category.{v} C] {S : C} {F G : Cᵒᵖ ⥤ Type s}
  {e : F ⟶ G} {z : G.obj (op S)} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  (B : Fiber e z A) {P Q : Pro.{w, t} C} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S} (f : P ⟶ Q)
  (h : f.pull (Q.stage j c) = P.stage i b)

variable {u : Over i} {v : Over j}
  (l : (overStage P b).diagram.obj u ⟶ (overStage Q c).diagram.obj v)
  (hl : P.stage u.left l.left = f.app v.left)

include hl in
theorem pullback_ι (A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}) (x : (diagram Q c A).obj (op v)) :
    pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h
      (colimit.ι (diagram Q c A) (op v) x) =
      colimit.ι (diagram P b A) (op u)
        ((A ⋙ AddCommGrpCat.uliftFunctor.{max w t}).map l.op x) :=
  congrArg (fun g : (diagram Q c A).obj (op v) ⟶ group P b A ↦ g x)
    (ι_pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h l hl)

theorem toSet_pullback (x : group Q c A) :
    B.toSet P b (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h x) =
      (extendSet F).map f.op (B.toSet Q c x) := by
  obtain ⟨v, y, rfl⟩ := exists_rep Q c x
  obtain ⟨u, l, hl⟩ := exists_over_stage f h v
  erw [pullback_ι f h l hl A, B.toSet_ι P b u, B.toSet_ι Q c v, atStage, atStage,
    extendSet_map_elementAt F P f hl]
  exact congrArg (elementAt F P u.left) (B.naturality l y.down).symm

include B in
/-- A bijection on total classes which also detects equality of base
classes induces an isomorphism of the group colimits. -/
theorem isIso_pullback (hf : Function.Bijective ((extendSet F).map f.op))
    (hg : Function.Injective ((extendSet G).map f.op)) :
    IsIso (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y he
    apply B.toSet_injective Q c
    apply hf.injective
    exact (B.toSet_pullback f h x).symm.trans
      ((congrArg (B.toSet P b) he).trans (B.toSet_pullback f h y))
  · intro y
    obtain ⟨x, hx⟩ := hf.surjective (B.toSet P b y)
    have hz : (extendSetMap e).app (op Q) x = elementAt G Q j (G.map c.op z) := by
      rw [← B.toSet_app Q c 0]
      apply hg
      have hn (w : (extendSet F).obj (op Q)) :
          (extendSet G).map f.op ((extendSetMap e).app (op Q) w) =
            (extendSetMap e).app (op P) ((extendSet F).map f.op w) :=
        ConcreteCategory.congr_hom ((extendSetMap e).naturality f.op).symm w
      rw [hn, hn, hx, ← B.toSet_pullback f h, toSet_app, toSet_app]
    obtain ⟨v, hv⟩ := B.exists_toSet Q c x hz
    refine ⟨v, B.toSet_injective P b ?_⟩
    exact (B.toSet_pullback f h v).trans ((congrArg ((extendSet F).map f.op) hv).trans hx)

end EtaleHomotopy.Pro.Slice.Fiber

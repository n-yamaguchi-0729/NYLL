/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Map
public import Mathlib.CategoryTheory.Elements

/-!
# A cofiltered index for pro-completion

Given a functor `F : D ⥤ C`, the completion of a pro-object `X` is
indexed by maps from `X` to the objects `F(T)`. For cofilteredness
it suffices to form cones and equalizations for maps out of ordinary
objects of `C`. The reduction uses a common stage of each finite
collection of representatives.
-/

@[expose] public section

open CategoryTheory

universe w t v u v' u'

namespace EtaleHomotopy.Pro.Reflection

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : D ⥤ C) (X : Pro.{w, t} C)

/-- A stage is a target together with a pro-map to its image. -/
abbrev Index := (F ⋙ X.toFunctor).Elements

/-- A stage represented by a map from a specific level. -/
def fromStage (i : X.I) {T : D} (f : X.diagram.obj i ⟶ F.obj T) : Index F X :=
  (F ⋙ X.toFunctor).elementsMk T (X.stage i f)

variable [∀ S : C, IsCofiltered (StructuredArrow S F)]

instance : IsCofiltered (Index F X) where
  nonempty := by
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := X.I)
    obtain ⟨A⟩ := IsCofiltered.nonempty (C := StructuredArrow (X.diagram.obj i) F)
    exact ⟨fromStage F X i A.hom⟩
  cone_objs A B := by
    obtain ⟨i, f, hf⟩ := X.exists_stage (T := F.obj A.obj) A.val
    obtain ⟨j, g, hg⟩ := X.exists_stage (T := F.obj B.obj) B.val
    obtain ⟨k, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs i j
    let U : StructuredArrow (X.diagram.obj k) F := StructuredArrow.mk (X.diagram.map a ≫ f)
    let V : StructuredArrow (X.diagram.obj k) F := StructuredArrow.mk (X.diagram.map b ≫ g)
    obtain ⟨W, p, q, _⟩ := IsCofilteredOrEmpty.cone_objs U V
    refine ⟨fromStage F X k W.hom, ⟨p.right, ?_⟩, ⟨q.right, ?_⟩, trivial⟩
    · exact (congrArg (X.stage k) (StructuredArrow.w p)).trans ((X.stage_refine a f).trans hf)
    · exact (congrArg (X.stage k) (StructuredArrow.w q)).trans ((X.stage_refine b g).trans hg)
  cone_maps {A B} p q := by
    obtain ⟨i, f, hf⟩ := X.exists_stage (T := F.obj A.obj) A.val
    have h : X.stage i (f ≫ F.map p.hom) = X.stage i (f ≫ F.map q.hom) := by
      rw [← post_stage, ← post_stage, hf]
      exact p.map_val.trans q.map_val.symm
    obtain ⟨k, a, ha⟩ := X.stage_eq_iff_same.mp h
    let U : StructuredArrow (X.diagram.obj k) F := StructuredArrow.mk (X.diagram.map a ≫ f)
    let V : StructuredArrow (X.diagram.obj k) F := StructuredArrow.mk (U.hom ≫ F.map p.hom)
    let s : U ⟶ V := StructuredArrow.homMk p.hom rfl
    let r : U ⟶ V := StructuredArrow.homMk q.hom (by
      change (X.diagram.map a ≫ f) ≫ F.map q.hom = (X.diagram.map a ≫ f) ≫ F.map p.hom
      rw [Category.assoc, Category.assoc, ha])
    obtain ⟨W, e, he⟩ := IsCofilteredOrEmpty.cone_maps s r
    refine ⟨fromStage F X k W.hom, ⟨e.right, ?_⟩, ?_⟩
    · exact (congrArg (X.stage k) (StructuredArrow.w e)).trans ((X.stage_refine a f).trans hf)
    · apply Functor.Elements.Hom.ext
      exact congrArg (fun z : W ⟶ V ↦ z.right) he

end EtaleHomotopy.Pro.Reflection

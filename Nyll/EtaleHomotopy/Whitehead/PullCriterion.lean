/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.MapDiagonal

/-!
# Extension and equality tests on representatives of a connected pro-map

A test by maps to a single target is reduced to extension and equality
at stages, with further refinements allowed in each assertion.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u v z

namespace EtaleHomotopy

variable {D : Type z} [Category.{v} D]

theorem Pro.exists_common_stage (X : Pro.{w, t} D) {T : D} (a b : X.To T) :
    ∃ (i : X.I) (x y : X.diagram.obj i ⟶ T), X.stage i x = a ∧ X.stage i y = b := by
  obtain ⟨j, x, rfl⟩ := X.exists_stage a
  obtain ⟨k, y, rfl⟩ := X.exists_stage b
  exact ⟨IsCofiltered.min j k, _, _, X.stage_refine (IsCofiltered.minToLeft j k) x,
    X.stage_refine (IsCofiltered.minToRight j k) y⟩

namespace Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} (f : P ⟶ Q)
  (F : ConnectedHoPointedSSet.{u} ⥤ D) (T : D)

theorem pull_surjective (h : ∀ (r : Stage f) (x : F.obj (P.diagram.obj r.i) ⟶ T),
    ∃ (s : Stage f) (d : Refinement s r) (y : F.obj (Q.diagram.obj s.j) ⟶ T),
      F.map s.a ≫ y = F.map (P.diagram.map d.left) ≫ x) :
    Function.Surjective (((Pro.map F).map f).pull : ((Pro.map F).obj Q).To T → _) := by
  intro a
  obtain ⟨i, x, rfl⟩ := ((Pro.map F).obj P).exists_stage a
  let j : Q.I := (IsCofiltered.nonempty (C := Q.I)).some
  obtain ⟨k, b, hb⟩ := f.exists_stage j
  let l := IsCofiltered.min (C := P.I) i k
  let u : l ⟶ i := IsCofiltered.minToLeft (C := P.I) i k
  let v : l ⟶ k := IsCofiltered.minToRight (C := P.I) i k
  let r : Stage f := ⟨l, j, P.diagram.map v ≫ b, (P.stage_refine v b).trans hb⟩
  obtain ⟨s, d, y, hy⟩ := h r (F.map (P.diagram.map u) ≫ x)
  refine ⟨((Pro.map F).obj Q).stage s.j y, (Pro.map_pull_stage_of_rep F s.rep y).trans ?_⟩
  erw [hy]
  exact (((Pro.map F).obj P).stage_refine d.left (F.map (P.diagram.map u) ≫ x)).trans
    (((Pro.map F).obj P).stage_refine u x)

theorem pull_injective (h : ∀ (r : Stage f) (x y : F.obj (Q.diagram.obj r.j) ⟶ T),
    F.map r.a ≫ x = F.map r.a ≫ y →
      ∃ (s : Stage f) (d : Refinement s r),
        F.map (Q.diagram.map d.right) ≫ x = F.map (Q.diagram.map d.right) ≫ y) :
    Function.Injective (((Pro.map F).map f).pull : ((Pro.map F).obj Q).To T → _) := by
  intro a b e
  obtain ⟨j, x, y, rfl, rfl⟩ := ((Pro.map F).obj Q).exists_common_stage a b
  obtain ⟨i, t, ht⟩ := f.exists_stage j
  have he := (Pro.map_pull_stage_of_rep F ht x).symm.trans (e.trans
    (Pro.map_pull_stage_of_rep F ht y))
  obtain ⟨l, p, hp⟩ := ((Pro.map F).obj P).stage_eq_iff_same.mp he
  let r : Stage f := ⟨l, j, P.diagram.map p ≫ t, (P.stage_refine p t).trans ht⟩
  have eq : F.map r.a ≫ x = F.map r.a ≫ y := by
    change F.map (P.diagram.map p ≫ t) ≫ x = F.map (P.diagram.map p ≫ t) ≫ y
    erw [F.map_comp, Category.assoc, Category.assoc]
    exact hp
  obtain ⟨s, d, hd⟩ := h r x y eq
  exact ((Pro.map F).obj Q).stage_eq_iff_same.mpr ⟨s.j, d.right, hd⟩

end Whitehead.Stage

end EtaleHomotopy

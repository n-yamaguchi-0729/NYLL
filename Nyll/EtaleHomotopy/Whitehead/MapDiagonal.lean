/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Diagonal
public import Nyll.EtaleHomotopy.Whitehead.Refinement

/-!
# Inverting a component after applying a functor

An isomorphism of images in a pro-category gives commuting triangles
on a refinement of the original representative. Both refinements are
in the original index categories, even when the diagonal exists only
in the category of images.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u v z

namespace EtaleHomotopy

variable {D : Type z} [Category.{v} D]

theorem Pro.map_pull_stage_of_rep {C : Type*} [Category* C] (F : C ⥤ D)
    {P Q : Pro.{w, t} C} {f : P ⟶ Q} {i : P.I} {j : Q.I}
    {a : P.diagram.obj i ⟶ Q.diagram.obj j} (h : P.stage i a = f.app j)
    {T : D} (x : F.obj (Q.diagram.obj j) ⟶ T) :
    ((Pro.map F).map f).pull (((Pro.map F).obj Q).stage j x) =
      ((Pro.map F).obj P).stage i (F.map a ≫ x) := by
  exact congrArg (((Pro.map F).obj P).post x) (congrArg (Pro.mapTo F P) h.symm)

namespace Whitehead.Stage

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (r : Stage f) (F : ConnectedHoPointedSSet.{u} ⥤ D)

theorem exists_diagonal [IsIso ((Pro.map F).map f)] :
    ∃ (s : Stage f) (d : Refinement s r)
      (m : F.obj (Q.diagram.obj s.j) ⟶ F.obj (P.diagram.obj r.i)),
      F.map s.a ≫ m = F.map (P.diagram.map d.left) ∧
        m ≫ F.map r.a = F.map (Q.diagram.map d.right) := by
  have hr : ((Pro.map F).obj P).stage r.i (F.map r.a) =
      ((Pro.map F).map f).app r.j := congrArg (Pro.mapTo F P) r.rep
  obtain ⟨j, v, m, e, h⟩ := Pro.exists_inverse_stage ((Pro.map F).map f) hr
  obtain ⟨i, a, u, ha, hu⟩ := r.exists_refinement (𝟙 r.i) v
  rw [Category.comp_id] at hu
  have ht : ((Pro.map F).obj P).stage i (F.map a ≫ m) =
      ((Pro.map F).obj P).stage i (F.map (P.diagram.map u)) := by
    refine (Pro.map_pull_stage_of_rep F ha m).symm.trans (h.trans ?_)
    exact (((Pro.map F).obj P).stage_refine u (𝟙 _)).symm.trans
      (congrArg (((Pro.map F).obj P).stage i) (Category.comp_id _))
  obtain ⟨k, b, hb⟩ := ((Pro.map F).obj P).stage_eq_iff_same.mp ht
  let s : Stage f := ⟨k, j, P.diagram.map b ≫ a, (P.stage_refine b a).trans ha⟩
  let p : s.Square r := ⟨b ≫ u, v, by
    change (P.diagram.map b ≫ a) ≫ Q.diagram.map v = P.diagram.map (b ≫ u) ≫ r.a
    erw [Category.assoc, hu, P.diagram.map_comp, Category.assoc]⟩
  obtain ⟨d, hd⟩ := p.realize
  refine ⟨s, d, m, ?_, ?_⟩
  · change F.map (P.diagram.map b ≫ a) ≫ m = F.map (P.diagram.map d.toSquare.left)
    erw [hd, F.map_comp, Category.assoc]
    change F.map (P.diagram.map b) ≫ F.map a ≫ m = F.map (P.diagram.map (b ≫ u))
    erw [P.diagram.map_comp, F.map_comp]
    exact hb
  · change m ≫ F.map r.a = F.map (Q.diagram.map d.toSquare.right)
    rw [hd]
    exact e

end Whitehead.Stage

end EtaleHomotopy

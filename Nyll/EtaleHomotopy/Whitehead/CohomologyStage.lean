/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyFiber

/-!
# Refinements witnessing marked cohomology equations

Equality of classes represented at one stage holds after a single
common refinement. For a source lifting problem we first choose a
square over the stage of the target representative, then refine only
the source to enforce the equation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open Pro LocalSystem.Homotopy

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}

private theorem equal_after_refine (F : ConnectedHoPointedSSet.{u}ᵒᵖ ⥤ Type (u + 1))
    {j : Q.I} (x y : F.obj (op (Q.diagram.obj j)))
    (e : elementAt F Q j x = elementAt F Q j y) :
    ∃ (k : Q.I) (l : k ⟶ j), F.map (Q.diagram.map l).op x = F.map (Q.diagram.map l).op y := by
  obtain ⟨m, p, q, hm⟩ := (elementAt_eq_iff F Q x y).mp e
  obtain ⟨k, d, hd⟩ := IsCofilteredOrEmpty.cone_maps p q
  refine ⟨k, d ≫ p, ?_⟩
  conv_rhs => rw [hd]
  rw [Q.diagram.map_comp, Q.diagram.map_comp, op_comp, op_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact congrArg (F.map (Q.diagram.map d).op) hm

variable (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f)
  {M : Ab.{u}} {q : ℕ} (a : Model M q (Q.diagram.obj r.j).obj)

include h in
/-- Equality of marked target values after restriction is witnessed on a strict refinement. -/
theorem exists_stage_total_kill (x y : Classes M q (Q.diagram.obj r.j).obj)
    (hx : (erase M q).app (op (Q.diagram.obj r.j).obj) x = a.includeValue 0)
    (hy : (erase M q).app (op (Q.diagram.obj r.j).obj) y = a.includeValue 0)
    (he : action r.a.hom x = action r.a.hom y) :
    ∃ (s : Stage f) (d : Refinement s r),
      action (Q.diagram.map d.right).hom x = action (Q.diagram.map d.right).hom y := by
  obtain ⟨j, v, hv⟩ := equal_after_refine (classesOnConnected M q) x y
    (r.target_marked_elementAt_eq h a x y hx hy he)
  obtain ⟨k, l, p, hk, e⟩ := r.exists_refinement (𝟙 _) v
  let s : Stage f := ⟨k, j, l, hk⟩
  let t : Square s r := ⟨p ≫ 𝟙 _, v, e⟩
  obtain ⟨d, hd⟩ := t.realize
  refine ⟨s, d, ?_⟩
  have eq : d.right = t.right := congrArg Square.right hd
  rw [eq]
  exact hv

include h in
/-- Every marked source value with these coefficients lifts on a strict refinement. -/
theorem exists_stage_total_lift (y : Classes M q (P.diagram.obj r.i).obj)
    (hy : (erase M q).app (op (P.diagram.obj r.i).obj) y = action r.a.hom (a.includeValue 0)) :
    ∃ (s : Stage f) (d : Refinement s r) (x : Classes M q (Q.diagram.obj s.j).obj),
      (erase M q).app (op (Q.diagram.obj s.j).obj) x =
        action (Q.diagram.map d.right).hom (a.includeValue 0) ∧
      action s.a.hom x = action (P.diagram.map d.left).hom y := by
  let F := classesOnConnected M q
  obtain ⟨v, x, hx, e⟩ := r.exists_marked_pullback_colimit h a y hy
  obtain ⟨k, l, p, hk, hl⟩ := r.exists_refinement (𝟙 _) v.hom
  let b := p ≫ 𝟙 r.i
  have ex : elementAt F P k (F.map l.op x) =
      elementAt F P k (F.map (P.diagram.map b).op y) :=
    (extendSet_map_elementAt F P f hk x).symm.trans (e.trans (elementAt_refine F P b y).symm)
  obtain ⟨k', u, hu⟩ := equal_after_refine F _ _ ex
  let s : Stage f := ⟨k', v.left, P.diagram.map u ≫ l, (P.stage_refine u l).trans hk⟩
  let t : Square s r := ⟨u ≫ b, v.hom, by
    change (P.diagram.map u ≫ l) ≫ Q.diagram.map v.hom = P.diagram.map (u ≫ b) ≫ r.a
    rw [Category.assoc, hl, P.diagram.map_comp u b, Category.assoc]⟩
  obtain ⟨d, hd⟩ := t.realize
  refine ⟨s, d, x, ?_, ?_⟩
  · have eq : d.right = t.right := congrArg Square.right hd
    rw [eq]
    exact hx
  · have eq : d.left = t.left := congrArg Square.left hd
    rw [eq]
    change F.map (P.diagram.map u ≫ l).op x = F.map (P.diagram.map (u ≫ b)).op y
    rw [P.diagram.map_comp, op_comp, op_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact hu

end EtaleHomotopy.Whitehead.Stage

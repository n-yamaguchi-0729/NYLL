/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Naturality
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Criterion
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.ModelChange

/-!
# Marked classes over a Whitehead stage

A cohomological equivalence is bijective on the fiber of continuous
marked classes defined by a fixed coefficient system. We express its
two consequences in the set colimit, keeping the marking as a separate
equation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open LocalSystem.Homotopy Pro

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f)
  {M : Ab.{u}} {q : ℕ} (a : Model M q (Q.diagram.obj r.j).obj)

include h in
/-- A source class with the prescribed marking lifts to a marked target class on a refinement. -/
theorem exists_marked_pullback_colimit (y : Classes M q (P.diagram.obj r.i).obj)
    (hy : (erase M q).app (op (P.diagram.obj r.i).obj) y = action r.a.hom (a.includeValue 0)) :
    ∃ (v : Over r.j) (x : Classes M q (Q.diagram.obj v.left).obj),
      (erase M q).app (op (Q.diagram.obj v.left).obj) x =
          action (Q.diagram.map v.hom).hom (a.includeValue 0) ∧
      (extendSet (classesOnConnected M q)).map f.op
        (elementAt (classesOnConnected M q) Q v.left x) =
        elementAt (classesOnConnected M q) P r.i y := by
  let F := classesOnConnected M q
  let B := coefficientFiber (S := Q.diagram.obj r.j) a
  have e : f.pull (Q.stage r.j (𝟙 _)) = P.stage r.i r.a :=
    (P.post_id (f.app r.j)).trans r.rep.symm
  obtain ⟨z, hz⟩ := B.exists_toSet P r.a (elementAt F P r.i y)
    ((extendSetMap_elementAt P (eraseOnConnected M q) r.i y).trans
      (congrArg (elementAt F P r.i) hy))
  obtain ⟨w, hw⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp
    (h.localIso a r.rep)).surjective z
  obtain ⟨v, x, hx⟩ := Slice.Fiber.exists_rep Q (𝟙 _) w
  let V := (Slice.overStage Q (i := r.j) (𝟙 _)).diagram.obj v
  refine ⟨v, B.inc V x.down, ?_, ?_⟩
  · refine (B.app V x.down).trans ?_
    change F.map (Q.diagram.map v.hom ≫ 𝟙 _).op _ = _
    rw [Category.comp_id]
    rfl
  · have hv : B.toSet Q (i := r.j) (𝟙 _) w = elementAt F Q v.left (B.inc V x.down) :=
      (congrArg (B.toSet Q (i := r.j) (𝟙 _)) hx.symm).trans (B.toSet_ι _ _ v x)
    exact (congrArg ((extendSet F).map f.op) hv.symm).trans
      ((B.toSet_pullback f e w).symm.trans ((congrArg (B.toSet P r.a) hw).trans hz))

include h in
/-- Equality after pullback is detected in the colimit of classes with fixed marking. -/
theorem target_marked_elementAt_eq (x y : Classes M q (Q.diagram.obj r.j).obj)
    (hx : (erase M q).app (op (Q.diagram.obj r.j).obj) x = a.includeValue 0)
    (hy : (erase M q).app (op (Q.diagram.obj r.j).obj) y = a.includeValue 0)
    (he : action r.a.hom x = action r.a.hom y) :
    elementAt (classesOnConnected M q) Q r.j x = elementAt (classesOnConnected M q) Q r.j y := by
  let F := classesOnConnected M q
  let B := coefficientFiber (S := Q.diagram.obj r.j) a
  have e : f.pull (Q.stage r.j (𝟙 _)) = P.stage r.i r.a :=
    (P.post_id (f.app r.j)).trans r.rep.symm
  have get (v : Classes M q (Q.diagram.obj r.j).obj)
      (hv : (erase M q).app (op (Q.diagram.obj r.j).obj) v = a.includeValue 0) :
      ∃ z, B.toSet Q (i := r.j) (𝟙 _) z = elementAt F Q r.j v := by
    apply B.exists_toSet
    exact (extendSetMap_elementAt Q (eraseOnConnected M q) r.j v).trans
      (congrArg (elementAt F Q r.j) (hv.trans (action_id (a.includeValue 0)).symm))
  obtain ⟨u, hu⟩ := get x hx
  obtain ⟨v, hv⟩ := get y hy
  have huv : u = v := by
    apply ((ConcreteCategory.isIso_iff_bijective _).mp (h.localIso a r.rep)).injective
    apply B.toSet_injective P r.a
    refine (B.toSet_pullback f e u).trans (Eq.trans ?_ (B.toSet_pullback f e v).symm)
    rw [hu, hv, extendSet_map_elementAt F P f r.rep, extendSet_map_elementAt F P f r.rep]
    exact congrArg (elementAt F P r.i) he
  exact hu.symm.trans ((congrArg (B.toSet Q (i := r.j) (𝟙 _)) huv).trans hv)

end EtaleHomotopy.Whitehead.Stage

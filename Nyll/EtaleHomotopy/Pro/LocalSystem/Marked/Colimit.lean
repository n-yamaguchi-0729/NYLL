/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Sharp
public import Nyll.EtaleHomotopy.Pro.Extension.NaturalTransformation

/-!
# Marked classes and refinements

Two representatives define the same class exactly when on a common
refinement there is a change of coefficients preserving the marked
fiber and carrying one class to the other.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

open LocalSystem

variable {M : AddCommGrpCat.{u}} {q : ℕ} (P : Pro.{w, t} PointedSSet.{u})

/-- A stage representative gives a continuous marked class. -/
def markedClassAt (i : P.I) (a : BasedClass M q (P.diagram.obj i)) :
    (markedCohomology M q).obj (op P) :=
  Pro.extendι (markedCohomologyFunctor M q ⋙ uliftFunctor.{w}) P i (ULift.up a.toClass)

/-- Each continuous marked class is represented on one stage. -/
theorem exists_markedClassAt (x : (markedCohomology M q).obj (op P)) :
    ∃ i a, markedClassAt P i a = x := by
  let D := P.diagram.op ⋙ markedCohomologyFunctor M q ⋙ uliftFunctor.{w}
  obtain ⟨j, y, h⟩ := Types.jointly_surjective D (colimit.isColimit _) x
  obtain ⟨a, e⟩ := MarkedCohomology.exists_rep (X := P.diagram.obj j.unop) (M := M) (q := q) y.down
  exact ⟨j.unop, a, (congrArg (fun z ↦ colimit.ι D j (ULift.up z)) e).trans h⟩

/-- Equality of marked classes is detected on a common refinement. -/
theorem markedClassAt_eq_iff {i j : P.I} (a : BasedClass M q (P.diagram.obj i))
    (b : BasedClass M q (P.diagram.obj j)) :
    markedClassAt P i a = markedClassAt P j b ↔
      ∃ (k : P.I) (l : k ⟶ i) (r : k ⟶ j),
        (a.pull (P.diagram.map l)).Related (b.pull (P.diagram.map r)) := by
  refine (Types.FilteredColimit.colimit_eq_iff
    (P.diagram.op ⋙ markedCohomologyFunctor M q ⋙ uliftFunctor.{w})
    (i := op i) (j := op j) (xi := ULift.up a.toClass) (xj := ULift.up b.toClass)).trans ?_
  constructor
  · rintro ⟨k, l, r, h⟩
    exact ⟨k.unop, l.unop, r.unop, BasedClass.toClass_eq_iff.mp (congrArg ULift.down h)⟩
  · rintro ⟨k, l, r, h⟩
    exact ⟨op k, l.op, r.op, congrArg ULift.up (BasedClass.toClass_eq_iff.mpr h)⟩

/-- Refinement does not change the represented class. -/
theorem markedClassAt_refine {i j : P.I} (f : i ⟶ j) (a : BasedClass M q (P.diagram.obj j)) :
    markedClassAt P i (a.pull (P.diagram.map f)) = markedClassAt P j a := by
  let D := P.diagram.op ⋙ markedCohomologyFunctor M q ⋙ uliftFunctor.{w}
  exact congrArg (fun g : D.obj (op j) ⟶ colimit D ↦ g (ULift.up a.toClass))
    (colimit.w D f.op)

/-- Pullback of a marked class at any representative of the corresponding component. -/
theorem markedCohomology_map_stage {Q : Pro.{w, t} PointedSSet.{u}}
    (f : P ⟶ Q) {i : P.I} {j : Q.I} {g : P.diagram.obj i ⟶ Q.diagram.obj j}
    (h : P.stage i g = f.app j) (a : BasedClass M q (Q.diagram.obj j)) :
    (markedCohomology M q).map f.op (markedClassAt Q j a) =
      markedClassAt P i (a.pull g) := by
  let F := markedCohomologyFunctor M q ⋙ uliftFunctor.{w}
  exact congrArg (fun k : F.obj (op (Q.diagram.obj j)) ⟶ Pro.extendObj F P ↦
    k (ULift.up a.toClass))
    ((Pro.extendι_map F f j).trans (congrArg (Pro.extendClass F P) h.symm))

end EtaleHomotopy.ProSSet

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Triangle
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Equality of continuous classes with a fixed marked system

On preconnected stages equality as marked classes detects equality
in the colimit of abelian groups. Equalize the two maps into the stage
of definition before using uniqueness at the base vertex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet.Marked

open LocalSystem

variable (P : Pro.{w, t} PointedSSet.{u}) {S : PointedSSet.{u}} {i : P.I}
  (b : P.diagram.obj i ⟶ S) {M : AddCommGrpCat.{u}} {q : ℕ} (a : BasedClass M q S)

/-- The class of an element of the local cohomology diagram. -/
def classAt (j : Over i) (x : (diagram P b a).obj (op j)) :
    (markedCohomology M q).obj (op P) :=
  markedClassAt P j.left (representative P b a j x)

/-- The marked class stays the same under refinement of the given triangle. -/
theorem classAt_map {j k : Over i} (l : j ⟶ k) (x : (diagram P b a).obj (op k)) :
    classAt P b a j ((diagram P b a).map l.op x) = classAt P b a k x := by
  unfold classAt
  rw [← representative_map, markedClassAt_refine]

/-- Two representatives which become equal in the group have the same marked class. -/
theorem classAt_eq_of_ι_eq {j k : Over i} (x : (diagram P b a).obj (op j))
    (y : (diagram P b a).obj (op k))
    (h : colimit.ι (diagram P b a) (op j) x = colimit.ι (diagram P b a) (op k) y) :
    classAt P b a j x = classAt P b a k y := by
  have : PreservesFilteredColimitsOfSize.{t, max w t} (forget AddCommGrpCat.{max w t u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t u, max w t u} _
  obtain ⟨r, s, l, e⟩ := (Concrete.colimit_rep_eq_iff_exists (diagram P b a) x y).mp h
  rw [← classAt_map P b a s.unop x, ← classAt_map P b a l.unop y]
  exact congrArg (classAt P b a r.unop) e

variable [∀ j : P.I, (P.diagram.obj j).right.IsPreconnected]

/-- The only marked change of a fixed system on a preconnected stage is the identity. -/
theorem representative_injective (j : Over i) {x y : (diagram P b a).obj (op j)}
    (h : (representative P b a j x).Related (representative P b a j y)) : x = y := by
  let r := a.pull (P.diagram.map j.hom ≫ b)
  exact ULift.ext (BasedClass.injective_of_preconnected (X := P.diagram.obj j.left)
    r.system r.mark q (BasedClass.toClass_eq_iff.mpr h))

/-- Equality as marked classes implies equality in the group colimit. -/
theorem ι_eq_of_classAt_eq {j k : Over i} (x : (diagram P b a).obj (op j))
    (y : (diagram P b a).obj (op k)) (h : classAt P b a j x = classAt P b a k y) :
    colimit.ι (diagram P b a) (op j) x = colimit.ι (diagram P b a) (op k) y := by
  obtain ⟨r, s, t, hr⟩ := (markedClassAt_eq_iff P _ _).mp h
  obtain ⟨v, e, he⟩ := IsCofilteredOrEmpty.cone_maps (s ≫ j.hom) (t ≫ k.hom)
  let u : Over i := Over.mk (e ≫ s ≫ j.hom)
  let p : u ⟶ j := Over.homMk (e ≫ s) (Category.assoc _ _ _)
  let l : u ⟶ k := Over.homMk (e ≫ t) ((Category.assoc _ _ _).trans he.symm)
  have hz : (diagram P b a).map p.op x = (diagram P b a).map l.op y := by
    apply representative_injective P b a u
    rw [← representative_map, ← representative_map]
    have h' := hr.pull (P.diagram.map e)
    rw [← BasedClass.pull_comp, ← BasedClass.pull_comp,
      ← P.diagram.map_comp, ← P.diagram.map_comp] at h'
    exact h'
  rw [← colimit.w (diagram P b a) p.op, ← colimit.w (diagram P b a) l.op,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hz]

end EtaleHomotopy.ProSSet.Marked

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Equality

/-!
# Continuous local cohomology as a fiber of marked classes

For a varying system, the operation replacing each value by zero
records the class of the system. The system supplied by the base
determines one such zero class. Its fiber is the underlying set of
the continuous local cohomology group on preconnected stages.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet.Marked

open LocalSystem

variable (P : Pro.{w, t} PointedSSet.{u}) {S : PointedSSet.{u}} {i : P.I}
  (b : P.diagram.obj i ⟶ S) {M : AddCommGrpCat.{u}} {q : ℕ} (a : BasedClass M q S)

/-- The continuous cohomology group on refinements over the given pointed base. -/
abbrev group : AddCommGrpCat.{max w t u} :=
  Pro.Slice.value (sliceCoefficients.{max w t} q a.system)
    ((Pro.map forgetPointedSSet).obj P) b.right

/-- Every group element comes from one refinement of the given stage. -/
theorem exists_ι (x : group P b a) :
    ∃ (j : Over i), ∃ v, colimit.ι (diagram P b a) (op j) v = x := by
  have : PreservesFilteredColimitsOfSize.{t, max w t} (forget AddCommGrpCat.{max w t u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t u, max w t u} _
  obtain ⟨j, v, h⟩ := Concrete.colimit_exists_rep (diagram P b a) x
  exact ⟨j.unop, v, h⟩

/-- Pass from an element of a fixed coefficient group to its marked class. -/
def toClass (x : group P b a) : (markedCohomology M q).obj (op P) :=
  classAt P b a (exists_ι P b a x).choose (exists_ι P b a x).choose_spec.choose

/-- The formula on any representative, independently of all choices. -/
theorem toClass_ι (j : Over i) (v : (diagram P b a).obj (op j)) :
    toClass P b a (colimit.ι (diagram P b a) (op j) v) = classAt P b a j v :=
  classAt_eq_of_ι_eq P b a _ _ (exists_ι P b a _).choose_spec.choose_spec

/-- The local group embeds when the marked stages are preconnected. -/
theorem toClass_injective [∀ j : P.I, (P.diagram.obj j).right.IsPreconnected] :
    Function.Injective (toClass P b a) := by
  intro x y h
  obtain ⟨j, v, rfl⟩ := exists_ι P b a x
  obtain ⟨k, w, rfl⟩ := exists_ι P b a y
  rw [toClass_ι, toClass_ι] at h
  exact ι_eq_of_classAt_eq P b a v w h

/-- Forgetting the value retains the class of the prescribed coefficient system. -/
theorem forget_toClass (x : group P b a) :
    (forgetMarkedValue M q).app (op P) (toClass P b a x) =
      markedClassAt P i ((a.pull b).withValue 0) := by
  obtain ⟨j, v, rfl⟩ := exists_ι P b a x
  rw [toClass_ι, classAt, forgetMarkedValue_stage]
  refine Eq.trans ?_ (markedClassAt_refine P j.hom ((a.pull b).withValue 0))
  rw [BasedClass.pull_zero]
  change markedClassAt P j.left ((a.pull (P.diagram.map j.hom ≫ b)).withValue 0) = _
  rw [BasedClass.pull_comp]

/-- Every class over this marked system is represented by an element of the local group. -/
theorem exists_toClass (x : (markedCohomology M q).obj (op P))
    (h : (forgetMarkedValue M q).app (op P) x = markedClassAt P i ((a.pull b).withValue 0)) :
    ∃ v, toClass P b a v = x := by
  obtain ⟨j, l, v, hv⟩ := exists_markedValue P (a.pull b) x h
  have ht : ∃ z, markedClassAt P j ((a.pull (P.diagram.map l ≫ b)).withValue z) = x := by
    rw [BasedClass.pull_comp]
    exact ⟨v, hv⟩
  obtain ⟨z, hz⟩ := ht
  refine ⟨colimit.ι (diagram P b a) (op (Over.mk l)) (ULift.up z), ?_⟩
  exact (toClass_ι P b a (Over.mk l) (ULift.up z)).trans hz

end EtaleHomotopy.ProSSet.Marked

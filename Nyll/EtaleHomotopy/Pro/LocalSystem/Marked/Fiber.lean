/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.ForgetValue

/-!
# The fiber of the forgetful map after refinement

For a marked system represented on a stage, the classes lying over it
can all be expressed on refinements of that stage with the prescribed
coefficients. If the stages are preconnected, equality in this fiber
is equality of cohomology classes after a single refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

open LocalSystem

variable {M : AddCommGrpCat.{u}} {q : ℕ} (P : Pro.{w, t} PointedSSet.{u})
  {i : P.I} (a : BasedClass M q (P.diagram.obj i))

/-- Choose representatives for a fiber over a fixed marked system. -/
theorem exists_markedValue (x : (markedCohomology M q).obj (op P))
    (hx : (forgetMarkedValue M q).app (op P) x = markedClassAt P i (a.withValue 0)) :
    ∃ (j : P.I) (l : j ⟶ i), ∃ v,
      markedClassAt P j ((a.pull (P.diagram.map l)).withValue v) = x := by
  obtain ⟨k, b, rfl⟩ := exists_markedClassAt P x
  rw [forgetMarkedValue_stage, markedClassAt_eq_iff] at hx
  obtain ⟨j, r, l, h⟩ := hx
  rw [BasedClass.pull_zero, BasedClass.pull_zero] at h
  obtain ⟨v, hv⟩ := BasedClass.exists_withValue h
  refine ⟨j, l, v, ?_⟩
  refine Eq.trans ?_ (markedClassAt_refine P r b)
  exact congrArg (fun z ↦ Pro.extendι (markedCohomologyFunctor M q ⋙ uliftFunctor.{w})
    P j (ULift.up z)) (BasedClass.toClass_eq_iff.mpr hv.symm)

/-- At a single stage, a pair of refinement maps can be made equal. -/
theorem markedClassAt_eq_iff_single (b : BasedClass M q (P.diagram.obj i)) :
    markedClassAt P i a = markedClassAt P i b ↔
      ∃ (j : P.I) (l : j ⟶ i),
        (a.pull (P.diagram.map l)).Related (b.pull (P.diagram.map l)) := by
  rw [markedClassAt_eq_iff]
  constructor
  · rintro ⟨j, l, r, h⟩
    obtain ⟨k, t, ht⟩ := IsCofilteredOrEmpty.cone_maps l r
    have e := h.pull (P.diagram.map t)
    rw [← BasedClass.pull_comp, ← BasedClass.pull_comp,
      ← P.diagram.map_comp, ← P.diagram.map_comp, ht] at e
    exact ⟨k, t ≫ r, e⟩
  · rintro ⟨j, l, h⟩
    exact ⟨j, l, l, h⟩

/-- Equality over a prescribed marked local system on preconnected stages. -/
theorem markedValue_eq_iff [∀ j : P.I, (P.diagram.obj j).right.IsPreconnected]
    (x y : (cohomologyFunctor _ q).obj a.system) :
    markedClassAt P i (a.withValue x) = markedClassAt P i (a.withValue y) ↔
      ∃ (j : P.I) (l : j ⟶ i),
        a.system.pullCohomology q (P.diagram.map l).right x =
          a.system.pullCohomology q (P.diagram.map l).right y := by
  rw [markedClassAt_eq_iff_single]
  refine exists_congr fun j ↦ exists_congr fun l ↦ ?_
  rw [BasedClass.pull_withValue, BasedClass.pull_withValue, ← BasedClass.toClass_eq_iff]
  exact (BasedClass.injective_of_preconnected (X := P.diagram.obj j)
    (a.pull (P.diagram.map l)).system (a.pull (P.diagram.map l)).mark q).eq_iff

end EtaleHomotopy.ProSSet

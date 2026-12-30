/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Fiber
public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProNaturality
public import Nyll.EtaleHomotopy.Pro.Completion.Forget

/-!
# The value of a marked class over a triangle

A representative of a class over a pointed map lives in the
cohomology group for the underlying unpointed map. We check
compatibility with the cohomology functor on the slice.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.LocalSystem.BasedClass

open ProSSet

variable {X Y S : PointedSSet.{u}} {M : AddCommGrpCat.{u}} {q : ℕ}
  (a : BasedClass M q S)

/-- Pull the marked system back and use the given class on the source. -/
def overValue (b : X ⟶ S)
    (z : (sliceCoefficients.{w} q a.system).obj (op (Over.mk b.right))) :
    BasedClass M q X :=
  (a.pull b).withValue (ULift.down z)

/-- Compatibility with pullback along an arbitrary commuting pointed triangle. -/
theorem overValue_pull {b : Y ⟶ S} {c : X ⟶ S} (f : X ⟶ Y) (h : f ≫ b = c)
    (z : (sliceCoefficients.{w} q a.system).obj (op (Over.mk b.right))) :
    (a.overValue b z).pull f =
      a.overValue c ((sliceCoefficients.{w} q a.system).map
        (Over.homMk f.right (show f.right ≫ b.right = c.right from
          congrArg Under.Hom.right h) : Over.mk c.right ⟶ Over.mk b.right).op z) := by
  subst c
  let K := (a.system.pullback b.right).pullback f.right
  let v := (a.system.pullback b.right).pullCohomology q f.right z.down
  have e := a.system.fiberPullbackIso_comp f.right b.right
    (map_baseVertex f) (map_baseVertex b) (map_baseVertex (f ≫ b))
  refine congrArg (fun m : K.fiber (baseVertex X) ≅ M ↦
    BasedClass.mk (X := X) (q := q) K m v) ?_
  exact (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ a.mark) e.symm)

end EtaleHomotopy.LocalSystem.BasedClass

namespace EtaleHomotopy.ProSSet.Marked

open LocalSystem

variable (P : Pro.{w, t} PointedSSet.{u}) {S : PointedSSet.{u}} {i : P.I}
  (b : P.diagram.obj i ⟶ S) {M : AddCommGrpCat.{u}} {q : ℕ} (a : BasedClass M q S)

/-- The diagram over refinements of `i` computing cohomology with the pulled-back system. -/
abbrev diagram : (Over i)ᵒᵖ ⥤ AddCommGrpCat.{max w t u} :=
  (Pro.Slice.overStage ((Pro.map forgetPointedSSet).obj P) b.right).diagram.op ⋙
    sliceCoefficients.{max w t} q a.system

/-- The representative on a refinement, with the mark supplied by the base. -/
def representative (j : Over i) (x : (diagram P b a).obj (op j)) :
    BasedClass M q (P.diagram.obj j.left) :=
  a.overValue.{max w t} (P.diagram.map j.hom ≫ b) x

/-- Refining a stage acts by pullback on representatives. -/
theorem representative_map {j k : Over i} (l : j ⟶ k) (x : (diagram P b a).obj (op k)) :
    (representative P b a k x).pull (P.diagram.map l.left) =
      representative P b a j ((diagram P b a).map l.op x) := by
  have h : P.diagram.map l.left ≫ P.diagram.map k.hom ≫ b = P.diagram.map j.hom ≫ b := by
    rw [← Category.assoc, ← P.diagram.map_comp, Over.w]
  exact a.overValue_pull.{max w t} _ h x

end EtaleHomotopy.ProSSet.Marked

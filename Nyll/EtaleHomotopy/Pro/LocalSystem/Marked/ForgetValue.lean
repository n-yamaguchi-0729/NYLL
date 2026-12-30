/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Colimit

/-!
# Recovering the fiber of marked cohomology

Replacing a class by zero remembers exactly the marked coefficient
system. The corresponding idempotent acts before and after passage to
a pro-object. It commutes with pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.LocalSystem

variable {X Y : PointedSSet.{u}} {M : AddCommGrpCat.{u}} {q : ℕ}

namespace BasedClass

/-- Keep the marked local system, and replace the cohomology class. -/
def withValue (a : BasedClass M q X) (x : (cohomologyFunctor X.right q).obj a.system) :
    BasedClass M q X :=
  { a with value := x }

/-- Equality of the two zero classes identifies the systems. Consequently
one can express the first class in the second system. -/
theorem exists_withValue {a b : BasedClass M q X}
    (h : (a.withValue 0).Related (b.withValue 0)) :
    ∃ x, a.Related (b.withValue x) := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨(cohomologyFunctor X.right q).map i.hom a.value, i, hi, rfl⟩

theorem Related.zero {a b : BasedClass M q X} (h : a.Related b) :
    (a.withValue 0).Related (b.withValue 0) := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, hi, map_zero ((cohomologyFunctor X.right q).map i.hom).hom⟩

theorem pull_withValue (a : BasedClass M q Y) (f : X ⟶ Y) (x) :
    (a.withValue x).pull f =
      (a.pull f).withValue (a.system.pullCohomology q f.right x) := rfl

theorem pull_zero (a : BasedClass M q Y) (f : X ⟶ Y) :
    (a.withValue 0).pull f = (a.pull f).withValue 0 :=
  congrArg (a.pull f).withValue (map_zero (a.system.pullCohomology q f.right).hom)

end BasedClass

/-- Forget a cohomology class by replacing it by the zero class of its marked system. -/
def forgetValue (M : AddCommGrpCat.{u}) (q : ℕ) :
    markedCohomologyFunctor M q ⟶ markedCohomologyFunctor M q where
  app X := TypeCat.ofHom (Quotient.map (sa := BasedClass.setoid M q X.unop)
    (sb := BasedClass.setoid M q X.unop) (fun a ↦ a.withValue 0)
    (fun _ _ h ↦ BasedClass.Related.zero h))
  naturality X Y f := by
    refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    obtain ⟨a, rfl⟩ := MarkedCohomology.exists_rep v
    exact congrArg BasedClass.toClass (a.pull_zero f.unop).symm

end EtaleHomotopy.LocalSystem

namespace EtaleHomotopy.ProSSet

open LocalSystem

/-- The underlying marked system of a continuous marked class, viewed with zero value. -/
def forgetMarkedValue (M : AddCommGrpCat.{u}) (q : ℕ) :
    markedCohomology.{w, t} M q ⟶ markedCohomology M q :=
  Pro.extendNatTrans (Functor.whiskerRight (forgetValue M q) uliftFunctor.{w})

variable {M : AddCommGrpCat.{u}} {q : ℕ} (P : Pro.{w, t} PointedSSet.{u})

theorem forgetMarkedValue_stage (i : P.I) (a : BasedClass M q (P.diagram.obj i)) :
    (forgetMarkedValue M q).app (op P) (markedClassAt P i a) =
      markedClassAt P i (a.withValue 0) := by
  let F := markedCohomologyFunctor M q ⋙ uliftFunctor.{w}
  exact congrArg (fun k : F.obj (op (P.diagram.obj i)) ⟶ Pro.extendObj F P ↦
    k (ULift.up a.toClass))
    (Pro.extendι_extendNatTrans (Functor.whiskerRight (forgetValue M q) uliftFunctor.{w}) P i)

end EtaleHomotopy.ProSSet

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopySlice
public import Nyll.EtaleHomotopy.Pro.Slices.FiberComparison

/-!
# Weak equivalences and continuous local cohomology on pro-homotopy types

Friedlander, Theorem 6.2 (a) ⇒ (c). A coefficient system is specified
on one stage of the target. The transition maps are defined for arbitrary
arrows in the localization. They need not admit a strict presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

open LocalSystem.Homotopy

namespace LocalSystem.Homotopy

variable (M : AddCommGrpCat.{u}) (q : ℕ)

/-- The marked classes on connected pointed homotopy types. -/
abbrev classesOnConnected : ConnectedHoPointedSSet.{u}ᵒᵖ ⥤ Type (u + 1) :=
  connectedInclusion.op ⋙ (homotopyMarked M q).leftOp

/-- Forget the cohomology element, keeping the marked system. -/
def eraseOnConnected : classesOnConnected M q ⟶ classesOnConnected M q :=
  Functor.whiskerLeft connectedInclusion.op (erase M q)

/-- Continuous marked classes are invariant under pro-weak equivalences. -/
theorem isIso_extendSet_of_weakEquivalence {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}}
    (f : P ⟶ Q) (hf : proWeakEquivalences ((Pro.map connectedInclusion).map f)) :
    IsIso ((Pro.extendSet (classesOnConnected M q)).map f.op) := by
  let F := unopUnop (Type (u + 1)) ⋙ uliftFunctor.{w}
  change IsIso (Pro.extendMap ((connectedInclusion ⋙ homotopyMarked M q).op ⋙ F) f)
  rw [← Pro.extendMap_map]
  have : IsIso ((Pro.map (connectedInclusion ⋙ homotopyMarked M q)).map f) := by
    rw [Pro.map_comp]
    exact Coskeleton.isIso_proMarked M q _ hf
  exact ((Pro.extend F).mapIso
    (asIso ((Pro.map (connectedInclusion ⋙ homotopyMarked M q)).map f)).op).isIso_hom

variable {M q} {S : ConnectedHoPointedSSet.{u}} (a : Model M q S.obj)

/-- On the slice the groups give precisely the fibers of the map forgetting the value. -/
def coefficientFiber :
    Pro.Slice.Fiber (eraseOnConnected M q) (S := S) (a.includeValue 0) (overCohomology a) where
  inc R := (overModel a R).includeValue
  inj R := (overModel a R).includeValue_injective
  app R x := ((overModel a R).erase_includeValue x).trans (overModel_zero a R)
  surj R x h := (overModel a R).exists_includeValue x (h.trans (overModel_zero a R).symm)
  naturality l x := overCohomology_map a l x

end LocalSystem.Homotopy

namespace ProHoPointedSSet

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {i : P.I} {j : Q.I}
  {S : ConnectedHoPointedSSet.{u}} {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S}
  {M : AddCommGrpCat.{u}} {q : ℕ} (a : Model M q S.obj)

/-- Continuous cohomology for the system defined over a given target. -/
abbrev localCohomology (P : Pro.{w, t} ConnectedHoPointedSSet.{u}) {i : P.I}
    (b : P.diagram.obj i ⟶ S) : AddCommGrpCat.{max w t u} :=
  Pro.Slice.Fiber.group P b (overCohomology a)

/-- Restriction of continuous local cohomology along a pro-map over the target. -/
abbrev localCohomologyPullback (f : P ⟶ Q) (h : f.pull (Q.stage j c) = P.stage i b) :
    localCohomology a Q c ⟶ localCohomology a P b :=
  Pro.Slice.pullback (overCohomology a ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h

/-- The local coefficient assertion of Theorem 6.2 for pro-maps over a common base. -/
theorem isIso_localCohomologyPullback_of_weakEquivalence (f : P ⟶ Q)
    (h : f.pull (Q.stage j c) = P.stage i b)
    (hf : proWeakEquivalences ((Pro.map connectedInclusion).map f)) :
    IsIso (localCohomologyPullback a f h) := by
  have he := (CategoryTheory.isIso_iff_bijective _).mp
    (isIso_extendSet_of_weakEquivalence M q f hf)
  exact (coefficientFiber a).isIso_pullback f h he he.injective

/-- Pull back a coefficient system given at one stage along any representative
of the indicated component of a pro-map. -/
def localCohomologyMap (f : P ⟶ Q) (a : Model M q (Q.diagram.obj j).obj)
    {l : P.diagram.obj i ⟶ Q.diagram.obj j} (hl : P.stage i l = f.app j) :
    localCohomology a Q (i := j) (𝟙 _) ⟶ localCohomology a P l :=
  localCohomologyPullback a f (c := 𝟙 _) (b := l) ((P.post_id (f.app j)).trans hl.symm)

/-- Any pro-weak equivalence between connected pointed homotopy types preserves
continuous cohomology with arbitrary small abelian local coefficients. -/
theorem isIso_localCohomologyMap_of_weakEquivalence (f : P ⟶ Q)
    (a : Model M q (Q.diagram.obj j).obj) {l : P.diagram.obj i ⟶ Q.diagram.obj j}
    (hl : P.stage i l = f.app j)
    (hf : proWeakEquivalences ((Pro.map connectedInclusion).map f)) :
    IsIso (localCohomologyMap f a hl) :=
  isIso_localCohomologyPullback_of_weakEquivalence a f (c := 𝟙 _) (b := l)
    ((P.post_id (f.app j)).trans hl.symm) hf

end ProHoPointedSSet

end EtaleHomotopy

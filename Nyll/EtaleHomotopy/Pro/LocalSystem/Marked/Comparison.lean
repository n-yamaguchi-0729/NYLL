/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Naturality
public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProPullback

/-!
# Invariance of continuous local cohomology

For a weak equivalence the map between marked classes is a bijection.
Naturality of forgetting the value restricts this bijection to the
fiber of the chosen system. This identifies the actual group
homomorphism on continuous local cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

open LocalSystem

variable {P Q : Pro.{w, t} PointedSSet.{u}} {S : PointedSSet.{u}} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S}

namespace Marked

variable {M : AddCommGrpCat.{u}} {q : ℕ} (a : BasedClass M q S) (f : P ⟶ Q)
  (h : f.pull (Q.stage j c) = P.stage i b)

include h in
/-- A class whose pullback has the prescribed marked system lies over the original system. -/
theorem forget_eq_of_pull_eq
    (hf : Function.Injective ((markedCohomology M q).map f.op))
    (z : (markedCohomology M q).obj (op Q)) (y : group P b a)
    (hz : (markedCohomology M q).map f.op z = toClass P b a y) :
    (forgetMarkedValue M q).app (op Q) z = markedClassAt Q j ((a.pull c).withValue 0) := by
  rw [← forget_toClass Q c a 0]
  apply hf
  have hn (w : (markedCohomology M q).obj (op Q)) :
      (markedCohomology M q).map f.op ((forgetMarkedValue M q).app (op Q) w) =
        (forgetMarkedValue M q).app (op P) ((markedCohomology M q).map f.op w) :=
    ConcreteCategory.congr_hom ((forgetMarkedValue M q).naturality f.op).symm w
  rw [hn, hn, hz, ← toClass_map a f h, forget_toClass, forget_toClass]

/-- A weak equivalence induces an isomorphism on the two slice colimits. -/
theorem isIso_map_of_weakEquivalence [∀ s : P.I, (P.diagram.obj s).right.IsPreconnected]
    [∀ s : Q.I, (Q.diagram.obj s).right.IsPreconnected]
    (hf : proWeakEquivalences ((Pro.map pointedHomotopyType).map f)) :
    IsIso (map a f h) := by
  have he := (CategoryTheory.isIso_iff_bijective _).mp
    (isIso_markedCohomology_of_weakEquivalence M q f hf)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y ex
    apply toClass_injective Q c a
    apply he.injective
    exact (toClass_map a f h x).symm.trans
      ((congrArg (toClass P b a) ex).trans (toClass_map a f h y))
  · intro y
    obtain ⟨z, hz⟩ := he.surjective (toClass P b a y)
    obtain ⟨x, hx⟩ := exists_toClass Q c a z (forget_eq_of_pull_eq a f h he.injective z y hz)
    refine ⟨x, toClass_injective P b a ?_⟩
    exact (toClass_map a f h x).trans
      ((congrArg ((markedCohomology M q).map f.op) hx).trans hz)

end Marked

variable [∀ s : P.I, (P.diagram.obj s).right.IsPreconnected]
  [∀ s : Q.I, (Q.diagram.obj s).right.IsPreconnected]

/-- Weak equivalences over a pointed space preserve continuous cohomology with
coefficients pulled back from it. -/
theorem isIso_localCohomologyPullback_of_weakEquivalence
    (q : ℕ) (L : LocalSystem S.right AddCommGrpCat.{u}) (f : P ⟶ Q)
    (h : f.pull (Q.stage j c) = P.stage i b)
    (hf : proWeakEquivalences ((Pro.map pointedHomotopyType).map f)) :
    IsIso (localCohomologyPullback q L ((Pro.map forgetPointedSSet).map f)
      (Marked.forget_over f h)) := by
  let a : BasedClass (L.fiber (baseVertex S)) q S := ⟨L, Iso.refl _, 0⟩
  exact IsIso.comp_isIso' (localCohomologyOverIso q L c.right (X :=
    (Pro.map forgetPointedSSet).obj Q)).isIso_hom
    (IsIso.comp_isIso' (Marked.isIso_map_of_weakEquivalence a f h hf)
      (localCohomologyOverIso q L b.right (X := (Pro.map forgetPointedSSet).obj P)).isIso_inv)

/-- The local coefficient part of Theorem 6.2 (a) ⇒ (c) for a pointed pro-map. -/
theorem isIso_localCohomologyMap_of_weakEquivalence
    (q : ℕ) (f : P ⟶ Q) (L : LocalSystem (Q.diagram.obj j).right AddCommGrpCat.{u})
    {l : P.diagram.obj i ⟶ Q.diagram.obj j} (hl : P.stage i l = f.app j)
    (hf : proWeakEquivalences ((Pro.map pointedHomotopyType).map f)) :
    IsIso (@localCohomologyMap ((Pro.map forgetPointedSSet).obj P)
      ((Pro.map forgetPointedSSet).obj Q) i j q ((Pro.map forgetPointedSSet).map f) L
      l.right (congrArg (Pro.mapTo forgetPointedSSet P) hl)) :=
  isIso_localCohomologyPullback_of_weakEquivalence (P := P) (Q := Q)
    (S := Q.diagram.obj j) (i := i) (j := j) (b := l) (c := 𝟙 _) q L f
    ((P.post_id (f.app j)).trans hl.symm) hf

end EtaleHomotopy.ProSSet

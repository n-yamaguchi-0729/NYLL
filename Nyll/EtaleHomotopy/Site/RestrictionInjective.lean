/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.KanEvaluation
public import Nyll.EtaleHomotopy.Site.LeftExtensionParts
public import Nyll.EtaleHomotopy.Site.OverAdjunction
public import Nyll.EtaleHomotopy.Site.RestrictionExact
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Restriction preserves injective sheaves

In a coefficient category with exact filtered colimits, extension from
one level preserves monomorphisms. The key point is the decomposition
of its Kan extension into a finite coproduct of filtered colimits.
This proves preservation of injectives by restriction, used in
Friedlander's proof of Proposition 2.4.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J] [∀ i j : J, Finite (i ⟶ j)]

open CategoryTheory.Limits Opposite

variable (X : J ⥤ Scheme.{u}) (n : J)
  (C : Type*) [Category* C] [Abelian C]
  [HasColimitsOfSize.{u, u + 1} C] [AB5OfSize.{u, u + 1} C]

/-- Levelwise left Kan extension preserves monomorphisms of presheaves. -/
theorem mono_lan_levelInclusion {F G : (X.obj n).Etaleᵒᵖ ⥤ C}
    (f : F ⟶ G) [Mono f] : Mono ((levelInclusion X n).op.lan.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro V
  let U := V.unop
  let L := (levelInclusion X n).op
  let p := CostructuredArrow.proj L (op U)
  have : Mono (Functor.whiskerLeft p f) := by
    rw [NatTrans.mono_iff_mono_app]
    intro j
    exact (NatTrans.mono_iff_mono_app f).mp inferInstance j.left
  have : Mono (colimMap (Functor.whiskerLeft p f)) :=
    (LeftExtension.labels n U).mono_colimMap _
  let e := lanEvaluationIso L C (op U)
  have : Mono (e.hom.app F ≫ colimMap (Functor.whiskerLeft p f)) := inferInstance
  exact mono_of_mono_fac (h := e.hom.app F ≫ colimMap (Functor.whiskerLeft p f))
    (e.hom.naturality f)

variable [HasSheafify (etaleTopology X) C]

instance : (leftExtension X n C).PreservesMonomorphisms where
  preserves {F G} f _ := by
    let g := (sheafToPresheaf (X.obj n).smallEtaleTopology C).map f
    have : Mono g := by unfold g; infer_instance
    have := mono_lan_levelInclusion X n C g
    exact inferInstanceAs (Mono ((presheafToSheaf (etaleTopology X) C).map
      ((levelInclusion X n).op.lan.map g)))

instance : (restrictSheaf X n C).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (restrictionLeftAdjunction X n C)

end EtaleHomotopy

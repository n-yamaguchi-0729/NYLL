/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Operations
public import Nyll.EtaleHomotopy.Pro.Simplicial.Pointed
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Vertex

/-!
# Cohomology classes with a marked coefficient system

To vary the space as well as the local system, keep track of a
class together with its system and a fixed identification of the
fiber at the base point. Isomorphisms of such pairs must preserve
this identification. On a connected space this rules out a
nontrivial action of automorphisms on classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem

/-- A representative of a local cohomology class with marked base fiber. -/
structure BasedClass (M : AddCommGrpCat.{u}) (q : ℕ) (X : PointedSSet.{u}) where
  /-- The local system in which the class takes values. -/
  system : LocalSystem X.right AddCommGrpCat.{u}
  /-- The identification of its base fiber. -/
  mark : system.fiber (baseVertex X) ≅ M
  /-- The class in the local cohomology group. -/
  value : (cohomologyFunctor X.right q).obj system

namespace BasedClass

variable {M : AddCommGrpCat.{u}} {q : ℕ} {X : PointedSSet.{u}} (a b c : BasedClass M q X)

/-- Change of coefficients preserving both the marking and the cohomology class. -/
def Related : Prop :=
  ∃ i : a.system ≅ b.system,
    i.hom.hom.app (op (X.right.elementsMk _ (baseVertex X))) ≫ b.mark.hom = a.mark.hom ∧
      (cohomologyFunctor X.right q).map i.hom a.value = b.value

theorem related_refl : a.Related a := by
  refine ⟨Iso.refl _, Category.id_comp _, ?_⟩
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
  rfl

variable {a b c}

theorem Related.symm (h : a.Related b) : b.Related a := by
  obtain ⟨i, hi, e⟩ := h
  refine ⟨i.symm, ?_, ?_⟩
  · erw [← hi, ← Category.assoc]
    have he := congrArg (fun k : b.system ⟶ b.system ↦
      k.hom.app (op (X.right.elementsMk _ (baseVertex X)))) i.inv_hom_id
    exact (congrArg (· ≫ b.mark.hom) he).trans (Category.id_comp _)
  · rw [← e, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
      Iso.symm_hom, i.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl

theorem Related.trans (h : a.Related b) (k : b.Related c) : a.Related c := by
  obtain ⟨i, hi, e⟩ := h
  obtain ⟨j, hj, d⟩ := k
  refine ⟨i ≪≫ j, ?_, ?_⟩
  · let p := op (X.right.elementsMk _ (baseVertex X))
    change (i.hom.hom.app p ≫ j.hom.hom.app p) ≫ c.mark.hom = _
    erw [Category.assoc, hj, hi]
  · rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, e, d]

/-- The equivalence relation on marked representatives. -/
def setoid (M : AddCommGrpCat.{u}) (q : ℕ) (X : PointedSSet.{u}) : Setoid (BasedClass M q X) :=
  ⟨Related, fun a ↦ a.related_refl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

end BasedClass

/-- Local cohomology classes up to isomorphism of the marked system. -/
def MarkedCohomology (M : AddCommGrpCat.{u}) (q : ℕ) (X : PointedSSet.{u}) :=
  _root_.Quotient (BasedClass.setoid M q X)

end EtaleHomotopy.LocalSystem

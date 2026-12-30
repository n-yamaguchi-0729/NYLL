/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Pull

/-!
# The contravariant functor of marked classes

On a preconnected simplicial set no two different classes of a fixed
marked system are identified by the quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : PointedSSet.{u}} {M : AddCommGrpCat.{u}} {q : ℕ}

/-- The class modulo changes of marked system. -/
def BasedClass.toClass (a : BasedClass M q X) : MarkedCohomology M q X :=
  Quotient.mk (BasedClass.setoid M q X) a

theorem BasedClass.toClass_eq_iff {a b : BasedClass M q X} :
    a.toClass = b.toClass ↔ a.Related b :=
  Quotient.eq

theorem MarkedCohomology.exists_rep (v : MarkedCohomology M q X) :
    ∃ a : BasedClass M q X, a.toClass = v :=
  Quotient.exists_rep v

/-- Pullback of marked classes. -/
def MarkedCohomology.pull (f : X ⟶ Y) : MarkedCohomology M q Y → MarkedCohomology M q X :=
  Quotient.map (sa := BasedClass.setoid M q Y) (sb := BasedClass.setoid M q X)
    (fun a ↦ a.pull f) (fun _ _ h ↦ BasedClass.Related.pull h f)

theorem BasedClass.pull_toClass (a : BasedClass M q Y) (f : X ⟶ Y) :
    MarkedCohomology.pull f a.toClass = (a.pull f).toClass := rfl

/-- Varying the pointed simplicial set with fixed abstract fiber and degree. -/
def markedCohomologyFunctor (M : AddCommGrpCat.{u}) (q : ℕ) :
    PointedSSet.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj X := MarkedCohomology M q X.unop
  map f := TypeCat.ofHom (MarkedCohomology.pull f.unop)
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    obtain ⟨a, rfl⟩ := MarkedCohomology.exists_rep v
    exact congrArg BasedClass.toClass a.pull_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    obtain ⟨a, rfl⟩ := MarkedCohomology.exists_rep v
    exact congrArg BasedClass.toClass (a.pull_comp g.unop f.unop)

/-- Fixing a marking on a preconnected space gives a faithful copy of the group
of cohomology classes in the total set of marked classes. -/
theorem BasedClass.injective_of_preconnected [X.right.IsPreconnected]
    (L : LocalSystem X.right AddCommGrpCat.{u}) (m : L.fiber (baseVertex X) ≅ M) (q : ℕ) :
    Function.Injective (fun x ↦ (BasedClass.mk (q := q) (X := X) L m x).toClass) := by
  intro x y h
  obtain ⟨i, hi, e⟩ := BasedClass.toClass_eq_iff.mp h
  have eq : i.hom = 𝟙 L := by
    apply hom_ext_of_vertex (baseVertex X)
    exact (cancel_mono m.hom).mp (hi.trans (Category.id_comp _).symm)
  change (cohomologyFunctor X.right q).map i.hom x = y at e
  rw [eq, CategoryTheory.Functor.map_id] at e
  exact e

end EtaleHomotopy.LocalSystem

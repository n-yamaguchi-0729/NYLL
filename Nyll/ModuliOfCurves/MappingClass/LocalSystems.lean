/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Orbifold
public import Nyll.EtaleFundamentalGroups.GaloisCategories.AutomorphismProfiniteCompletion
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality

/-!
# Finite local systems of an orbifold quotient

The projection to the acting group gives an equivalence of finite local
systems with finite actions when the parameter space is simply connected.
We keep track of evaluation at a lifted point, so that the resulting
profinite isomorphism has a specified fiber functor.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Orbifold

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete
open LocalClassFieldTheory

universe u v w

variable {C : Type v} [Category.{w} C] {G : Type u} [Group G]

/-- Based loops identified by projection to the group of components. -/
def loops (p : C ⥤ SingleObj G) [p.IsEquivalence] (x : C) : Aut x ≃* G where
  toFun f := p.map f.asIso.hom
  invFun g := Aut.of <| (Functor.FullyFaithful.ofFullyFaithful p).preimageIso
    (asIso (show p.obj x ⟶ p.obj x from g))
  left_inv f := by
    apply Aut.ext
    apply Iso.ext
    apply p.map_injective
    exact (Functor.FullyFaithful.ofFullyFaithful p).map_preimage _
  right_inv g :=
    (Functor.FullyFaithful.ofFullyFaithful p).map_preimage (show p.obj x ⟶ p.obj x from g)
  map_mul' f g := p.map_comp g.asIso.hom f.asIso.hom

/-- Evaluation on finite local systems at a given point. -/
abbrev fiber (x : C) : (C ⥤ FintypeCat.{u}) ⥤ FintypeCat.{u} :=
  (evaluation _ _).obj x

variable (G) [TopologicalSpace G] [DiscreteTopology G]

/-- Continuity follows from discreteness of both the group and the finite set. -/
theorem allContinuous (A : Action FintypeCat.{u} G) : A.IsContinuous := by
  rw [Action.isContinuous_def]
  let : DiscreteTopology ((forget₂ (Action FintypeCat.{u} G) TopCat).obj A) :=
    ⟨rfl⟩
  exact continuous_of_discreteTopology

/-- Every action of the discrete group on a finite set is continuous. -/
def forgetContinuity : ContAction FintypeCat.{u} G ≌ Action FintypeCat.{u} G := by
  let U := (Action.isContinuous FintypeCat.{u} G).ι
  letI : U.IsEquivalence :=
    { faithful := inferInstance
      full := inferInstance
      essSurj := ⟨fun A => ⟨⟨A, allContinuous G A⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact U.asEquivalence

variable {G} (p : C ⥤ SingleObj G) [p.IsEquivalence]

/-- A projection to a one-object groupoid inducing an equivalence
identifies finite local systems with finite actions of the group. -/
def localSystems : ContAction FintypeCat.{u} G ≌ (C ⥤ FintypeCat.{u}) :=
  ((forgetContinuity G).trans (Action.functorCategoryEquivalence FintypeCat.{u} G)).trans
    p.asEquivalence.congrLeft.symm

/-- The fiber of this local system is the original finite set. -/
def fiberIso (x : C) :
    (localSystems p).functor ⋙ fiber.{u} x ≅
      forget₂ (ContAction FintypeCat.{u} G) FintypeCat :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable [IsTopologicalGroup G]

/-- The automorphisms of the fiber functor on the finite local systems of
the quotient form the profinite completion of the discrete group. -/
def profiniteGroup (x : C) :
    Aut (fiber.{u} x) ≃ₜ* TopologicalProfiniteCompletion G :=
  (autEquivOfCompIsoOfEquivalence (localSystems p).functor (fiberIso p x)).trans
    (FiniteContinuousAction.profiniteCompletionEquivAutForget G).symm

end Nyll.ModuliOfCurves.Orbifold

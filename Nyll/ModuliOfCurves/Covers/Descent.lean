/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Classification
public import Nyll.ModuliOfCurves.Covers.Equivalence
public import Nyll.ModuliOfCurves.Covers.Universe
public import StacksFrontier.CategoryTheory.Sites.Stack.Functoriality.PullbackStackEquivalence

/-!
# Descent along a presentation

Restriction of cartesian finite étale covers along a stackification
is an equivalence. We use Tag 04W9 with target the stack in Tag 0BLZ.
This also computes the isomorphism of fiber groups, at any point
presented on the source.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w t

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type v} [Category.{max u t} D] {E : Type w} [Category.{max u t} E]
  {r : D ⥤ BigFppfOver B S hS} {y : E ⥤ D}

local notation "FÉt" => finiteEtaleProjection B S hS
local notation "J" => BigFppfOver.topology B S hS
local notation "b" => r ⋙ BigFppfOver.toScheme B S hS

/-- Classifying the restricted cover agrees with restricting the classifier over the site. -/
theorem restrict_classify (h : (y ⋙ r).IsFibredOneMorphism r y) :
    restrict b y ⋙ classify (y ⋙ r) = classify r ⋙ Functor.restrictMor (q := FÉt) h := rfl

variable [r.IsFibered] [(y ⋙ r).IsFibered]
  (hr : r.IsFiberedInGroupoids) (hy : (y ⋙ r).IsFiberedInGroupoids)
  (h : (y ⋙ r).IsFibredOneMorphism r y)
  (hobj : ∀ (U : BigFppfOver B S hS) (x : r.Fiber U), ∃ R ∈ BigFppfOver.topology B S hS U,
    ∀ ⦃V : BigFppfOver B S hS⦄ ⦃f : V ⟶ U⦄, R.arrows f →
      (Functor.fiberFunctorOfCompEq h.comp_eq V).essImage (Functor.pullbackFiber r x f))

include hr hy hobj

/-- The two local comparison conditions of Tag 02ZN suffice for descent of all covers.
There is no effective descent assumption on the category of tests. -/
theorem restrict_descent
    (hmor : ∀ (U : BigFppfOver B S hS) (x z : (y ⋙ r).Fiber U),
      Presheaf.IsLocallyInjective ((J).over U) (h.morPresheafMap x z) ∧
        Presheaf.IsLocallySurjective ((J).over U) (h.morPresheafMap x z)) :
    (restrict b y).IsEquivalence := by
  let A := BasedCategory.ofFunctor FÉt
  let L := BasedCategory.ulift.{u, u + 1, u, u + 1, t, 0} A
  have hstack : L.p.IsStack J :=
    BasedCategory.isStack_ulift A J (finiteEtaleProjection_isStack B S hS)
  let : L.p.IsFibered := hstack.isFibered
  let : (Functor.restrictMor (q := L.p) h).IsEquivalence :=
    Functor.Stackification.restrict_isEquivalence h hmor hstack.isMorSheaf hobj
      hstack.hasEffectiveDescent
  let e : r.FibredMor FÉt ≌ r.FibredMor L.p := liftTarget.{_, _, t} r A
  let f : (y ⋙ r).FibredMor FÉt ≌ (y ⋙ r).FibredMor L.p := liftTarget.{_, _, t} (y ⋙ r) A
  let : (Functor.restrictMor (q := FÉt) h ⋙ f.functor).IsEquivalence :=
    inferInstanceAs ((e.functor ⋙ Functor.restrictMor (q := L.p) h).IsEquivalence)
  let : (Functor.restrictMor (q := FÉt) h).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ f.functor
  let : (classify r).IsEquivalence := (classification hr).isEquivalence_functor
  let : (classify (y ⋙ r)).IsEquivalence := (classification hy).isEquivalence_functor
  let : (restrict b y ⋙ classify (y ⋙ r)).IsEquivalence := by
    rw [restrict_classify.{u, v, w, t} h]
    infer_instance
  exact Functor.isEquivalence_of_comp_right (restrict b y) (classify (y ⋙ r))

variable [y.Full] [y.Faithful]

/-- In the fully faithful case only local essential surjectivity remains to check. -/
theorem restrict_descent_of_fullyFaithful : (restrict b y).IsEquivalence := by
  apply restrict_descent.{u, v, w, t} hr hy h hobj
  intro U x z
  let : IsIso (h.morPresheafMap x z) := Comma.isIso_morPresheafMap_of_fullyFaithful h x z
  exact ⟨inferInstance, inferInstance⟩

end Nyll.ModuliOfCurves.Cover

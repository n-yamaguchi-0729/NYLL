/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Descent
public import Nyll.ModuliOfCurves.Covers.Stack
public import StacksFrontier.CategoryTheory.Sites.Stackification.GroupoidStackification
public import StacksFrontier.CategoryTheory.Sites.Stackification.Stackification

/-!
# Cartesian covers of the associated fppf stack

Tag 02ZN constructs an explicit stackification in large universes.
We identify its covers and the group at any presented point by
restriction to the original category fibred in groupoids.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w v' w'

section Transport

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {q : E ⥤ Scheme.{u}} (y : E ⥤ D)
  (h : y ⋙ r = q) [(restrict r y).IsEquivalence]

/-- Restriction induces a group isomorphism, transporting the given base point. -/
def mapEquivOver (a : E) {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ q.obj a) :
    Aut (fiber q a z) ≃ₜ* Aut (fiber r (y.obj a) (imagePoint y h a z)) := by
  subst q
  exact mapEquiv r y a z

theorem mapEquivOver_apply (a : E) {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ q.obj a)
    (σ : Aut (fiber q a z)) :
    mapEquivOver y h a z σ = mapOver y h a z σ := by
  subst q
  exact mapEquiv_apply r y a z σ

end Transport

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "J" => BigFppfOver.topology B S hS
local notation "H" => BigFppfOver.toScheme B S hS

private theorem restrict_large {D E : Type (u + 1)} [Category.{u + 1} D] [Category.{u + 1} E]
    {p : E ⥤ BigFppfOver B S hS} {r : D ⥤ BigFppfOver B S hS} {y : E ⥤ D}
    [r.IsFibered] [p.IsFibered] (hr : r.IsFiberedInGroupoids) (hp : p.IsFiberedInGroupoids)
    (h : p.IsFibredOneMorphism r y)
    (hmor : ∀ (U : BigFppfOver B S hS) (x z : p.Fiber U),
      Presheaf.IsLocallyInjective ((J).over U) (h.morPresheafMap x z) ∧
        Presheaf.IsLocallySurjective ((J).over U) (h.morPresheafMap x z))
    (hobj : ∀ (U : BigFppfOver B S hS) (x : r.Fiber U), ∃ R ∈ J U,
      ∀ ⦃V : BigFppfOver B S hS⦄ ⦃f : V ⟶ U⦄, R.arrows f →
        (Functor.fiberFunctorOfCompEq h.comp_eq V).essImage (Functor.pullbackFiber r x f)) :
    (restrict (r ⋙ H) y).IsEquivalence := by
  have he := h.comp_eq
  subst p
  exact restrict_descent.{u, u + 1, u + 1, u + 1} hr hp h hobj hmor

variable {E : Type (u + 1)} [Category.{u + 1} E] {p : E ⥤ BigFppfOver B S hS}
  [p.IsFibered] (hp : p.IsFiberedInGroupoids)

include hp in
/-- The associated stack is fibred in groupoids, including at points added by descent. -/
theorem associated_in_groupoids : (p.stageThreeProj J).IsFiberedInGroupoids := by
  obtain ⟨hs, hm, ho⟩ := Functor.isStackification_toStageThree.{0} p J
  exact Functor.Stackification.isFiberedInGroupoids_of_isStackification hp hs
    (Functor.isFibredOneMorphism_toStageThree p J) hm ho

include hp in
/-- No new finite étale covering data are needed after stackification. -/
theorem restrict_associated :
    (restrict (p.stageThreeProj J ⋙ H) (p.toStageThree J)).IsEquivalence := by
  obtain ⟨_, hm, ho⟩ := Functor.isStackification_toStageThree.{0} p J
  exact restrict_large (associated_in_groupoids hp) hp
    (Functor.isFibredOneMorphism_toStageThree p J) hm ho

/-- The comparison for schemes underlying tests. -/
theorem associated_over : p.toStageThree J ⋙ p.stageThreeProj J ⋙ H = p ⋙ H :=
  congrArg (· ⋙ H) (Functor.toStageThree_comp_stageThreeProj p J)

/-- A group comparison induced by the actual map to the associated stack. -/
def associatedGroup (a : E) {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ (p ⋙ H).obj a) :
    Aut (fiber (p ⋙ H) a z) ≃ₜ*
      Aut (fiber (p.stageThreeProj J ⋙ H) ((p.toStageThree J).obj a)
        (imagePoint _ (associated_over (p := p)) a z)) := by
  let := restrict_associated hp
  exact mapEquivOver _ (associated_over (p := p)) a z

end Nyll.ModuliOfCurves.Cover

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.UnitYonedaTransport

/-!
# Pullback on self-extensions in finite-level duality

The comparison between cohomology in the original universe and
self-extensions in the larger universe commutes with inverse image.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.ExtUnitAction Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

-- Transfer a commuting square through the inverse of a comparison before
-- composing with the second comparison. Only the additive equivalences
-- enter the cancellation, so the cohomology functors stay folded.
private theorem pullback_symm_trans
    {A B C A' B' C' : Type*} [Add A] [Add B] [Add C] [Add A'] [Add B'] [Add C']
    (a : A ≃+ B) (b : A' ≃+ B') (u : A ≃+ C) (v : A' ≃+ C')
    (p : A → A') (q : B → B') (t : C → C')
    (hp : ∀ x, b (p x) = q (a x)) (ht : ∀ x, v (p x) = t (u x)) (x : B) :
    b.symm.trans v (q x) = t (a.symm.trans u x) := by
  have h : b.symm (q x) = p (a.symm x) := by
    apply b.injective
    rw [AddEquiv.apply_symm_apply, hp, AddEquiv.apply_symm_apply]
  exact (congrArg v h).trans (ht _)

variable (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)

local notation "Λ₀" => ZMod (ℓ ^ (r + 1))

/-- Simultaneous comparison in all degrees for a morphism of schemes. -/
theorem exists_finiteLevelYonedaEquiv_pullback :
    let G := etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (r + 1))) f
    ∃ e : G.obj (unitAtLevel X ℓ r) ≅ unitAtLevel Y ℓ r,
      ∀ i (x : finiteLevelCohomology X ℓ r i),
        finiteLevelYonedaEquiv Y ℓ r i (finiteLevelCohomologyPullback ℓ f r i x) =
          selfExtCoordinates e i ((finiteLevelYonedaEquiv X ℓ r i x).mapExactFunctor G) := by
  refine Exists.imp ?_ (exists_unitCohomologyYonedaEquiv_pullback f Λ₀)
  intro e he i
  exact pullback_symm_trans
    (finiteLevelConstantModuleEquiv X ℓ r i) (finiteLevelConstantModuleEquiv Y ℓ r i)
    (unitCohomologyYonedaEquiv X Λ₀ i) (unitCohomologyYonedaEquiv Y Λ₀ i)
    (etaleConstantCohomologyPullbackMap f (ULift.{u} Λ₀)
      (ModuleCat.of (ULift.{u} Λ₀) (ULift.{u} Λ₀)) i)
    (finiteLevelCohomologyPullback ℓ f r i)
    (fun z : Ext.{u + 1} (unitAtLevel X ℓ r) (unitAtLevel X ℓ r) i =>
      selfExtCoordinates e i (z.mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ₀ f)))
    (finiteLevelConstantModuleEquiv_pullback ℓ f r i) (he i)

end EtaleCohomology.Classical

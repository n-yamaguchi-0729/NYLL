/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.ClassifyingGroup
public import Nyll.ModuliOfCurves.Covers.EquivariantProduct
public import Nyll.ModuliOfCurves.Covers.Projection

/-!
# The structural map of the classifying stack

At the trivial torsor, the map to the base really is projection to the
second factor. This follows from compatibility with the map from the
constant groupoid into its associated stack and with the universe lift.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.ClassifyingStack

open CategoryTheory AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (k : Type u) [Field k] (hk : B.Contains (Spec (.of k)))
  (G : Type u) [Group G] {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ Spec (.of k))

local notation "S" => Spec (CommRingCat.of k)
local notation "H" => BigFppfOver.toScheme B S hk
local notation "d" => baseTest B S hk
local notation "a" => liftObject B S hk G d
local notation "P" => BasedCategory.p (large B S hk G)

/-- The map induced by the projection BG to the base site. -/
def projection : Aut (fiberAt B k hk G z) →ₜ* Aut (Cover.fiber H d z) :=
  Cover.associatedProjection (p := P) a z

/-- Transport the group of the trivial presentation to the associated stack. -/
def presentationGroup :
    Aut (Cover.fiber (FiniteActions.test G H) (SingleObj.star G, d) z) ≃ₜ*
      Aut (fiberAt B k hk G z) :=
  (lowerGroup B k hk G z).symm.trans (Cover.associatedGroup (large_fibred B S hk G) a z)

theorem projection_presentation
    (τ : Aut (Cover.fiber (FiniteActions.test G H) (SingleObj.star G, d) z)) :
    projection B k hk G z (presentationGroup B k hk G z τ) =
      Cover.map H (trivial B S hk G) (SingleObj.star G, d) z τ := by
  obtain ⟨σ, rfl⟩ := (lowerGroup B k hk G z).surjective τ
  change Cover.associatedProjection (p := P) a z
    (Cover.associatedGroup (large_fibred B S hk G) a z
      ((lowerGroup B k hk G z).symm (lowerGroup B k hk G z σ))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  refine (Cover.associatedProjection_group (p := P) a z (large_fibred B S hk G) σ).trans ?_
  let e := BasedCategory.uliftEquivalence.{u, u + 1, u, u + 1, u + 1, 0}
    (BasedCategory.ofFunctor (trivial B S hk G))
  exact Cover.map_comp H (trivial B S hk G) e.equiv.inverse a z σ

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] [IsSepClosed Ω]

/-- The group of a constant finite classifying stack over an arbitrary field. -/
def productGroup : G × Aut (Cover.fiber H d z) ≃ₜ* Aut (fiberAt B k hk G z) :=
  (FiniteActions.equivariantProduct G H d z).trans (presentationGroup B k hk G z)

theorem projection_product (g : G) (σ : Aut (Cover.fiber H d z)) :
    projection B k hk G z (productGroup B k hk G z (g, σ)) = σ :=
  (projection_presentation B k hk G z _).trans
    (FiniteActions.equivariantProduct_projection G H d z g σ)

theorem product_inertia (g : G) :
    productGroup B k hk G z (g, 1) =
      presentationGroup B k hk G z
        (Cover.inertia (FiniteActions.test G H) (SingleObj.star G, d) z
          (FiniteActions.stabilizer G H d g)) :=
  congrArg (presentationGroup B k hk G z)
    (FiniteActions.equivariantProduct_inertia G H d z g)

end Nyll.ModuliOfCurves.ClassifyingStack

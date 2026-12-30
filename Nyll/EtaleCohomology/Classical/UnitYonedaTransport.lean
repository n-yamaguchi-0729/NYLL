/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.RegularPullback
public import Nyll.EtaleCohomology.Classical.UnitTransport

/-!
# Pullback and change of universe for constant coefficients

Compare module cohomology with self-extensions of the unit in the
larger category, for an arbitrary small commutative coefficient ring.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.ExtUnitAction Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

-- Compute the square before specializing the coefficient ring to a
-- universe lift. The target groups can then come from a different site.
private theorem transport_regular (R : Type u) [CommRing R] (i : ℕ)
    {D D' : Type*}
    (u : Ext.{u} (regularCoefficient X R) (regularCoefficient X R) i → D)
    (v : Ext.{u} (regularCoefficient Y R) (regularCoefficient Y R) i → D')
    (c : etaleCohomology X R (regularCoefficient X R) i → D)
    (d : etaleCohomology Y R (regularCoefficient Y R) i → D')
    (t : D → D')
    (hc : ∀ x, c x =
      u ((etaleConstantModuleExtCohomologyEquiv X R (regularCoefficient X R) i).symm x))
    (hd : ∀ y, d y =
      v ((etaleConstantModuleExtCohomologyEquiv Y R (regularCoefficient Y R) i).symm y))
    (ht :
      let a := (etalePullbackConstantIso f R).app (ModuleCat.of R R)
      ∀ z : Ext.{u} (regularCoefficient X R) (regularCoefficient X R) i,
        v (sandwich a.inv (z.mapExactFunctor (etalePullback f R)) a.hom) = t (u z)) :
    ∀ x, d (etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) i x) = t (c x) := by
  intro x
  rw [hc, hd, pullback_regular_ext]
  exact ht _

/-- The cohomology comparison commutes with pullback. One isomorphism
of the units identifies the two actions in all degrees. -/
theorem exists_unitCohomologyYonedaEquiv_pullback (Λ : Type) [CommRing Λ] :
    let G := etaleModuleInverseImage.{u, 0} Λ f
    ∃ e : G.obj (constantModuleSheaf Λ X.smallEtaleTopology) ≅
        constantModuleSheaf Λ Y.smallEtaleTopology,
      ∀ i (x : etaleCohomology X (ULift.{u} Λ) (liftedUnitSheaf X Λ) i),
        unitCohomologyYonedaEquiv Y Λ i
          (etaleConstantCohomologyPullbackMap f (ULift.{u} Λ)
            (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ)) i x) =
          selfExtCoordinates e i ((unitCohomologyYonedaEquiv X Λ i x).mapExactFunctor G) := by
  refine Exists.imp ?_ (exists_unitExtLift_pullback f Λ)
  intro e he i
  exact transport_regular f (ULift.{u} Λ) i (unitExtLift X Λ i) (unitExtLift Y Λ i)
    (unitCohomologyYonedaEquiv X Λ i) (unitCohomologyYonedaEquiv Y Λ i)
    (fun z : Ext.{u + 1} (constantModuleSheaf Λ X.smallEtaleTopology : EtaleModules.{u, 0} Λ X)
        (constantModuleSheaf Λ X.smallEtaleTopology) i =>
      selfExtCoordinates e i (z.mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ f)))
    (unitCohomologyYonedaEquiv_apply_regular X Λ i)
    (unitCohomologyYonedaEquiv_apply_regular Y Λ i) (he i)

end EtaleCohomology.Classical

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteYoneda
public import Nyll.EtaleCohomology.Classical.FiniteLevelCupPullback
import Nyll.EtaleCohomology.Classical.UnitExtKernel
import Nyll.EtaleCohomology.Classical.PullbackExtKernel

/-!
# Kernels of the restrictions in the Yoneda description of cup

The small module pullback is conjugation of the extension by the
two constant-sheaf isomorphisms. Both cancel when testing for zero.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology

namespace EtaleCohomology.Classical

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- A class restricting to zero gives a self-extension which vanishes
under the actual inverse image on large module sheaves. -/
theorem finiteLevelYonedaEquiv_inverseImage_eq_zero (ℓ : ℕ) [Fact ℓ.Prime] (r a : ℕ)
    (x : finiteLevelCohomology X ℓ r a) (hx : finiteLevelCohomologyPullback ℓ f r a x = 0) :
    (finiteLevelYonedaEquiv X ℓ r a x).mapExactFunctor
      (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (r + 1))) f) = (0 : Ext.{u + 1} _ _ a) := by
  let R := ULift.{u} (ZMod (ℓ ^ (r + 1)))
  let e := finiteLevelConstantModuleEquiv X ℓ r a
  have hv : etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) a (e.symm x) = 0 := by
    apply (finiteLevelConstantModuleEquiv Y ℓ r a).injective
    rw [map_zero]
    exact (finiteLevelConstantModuleEquiv_pullback ℓ f r a (e.symm x)).trans
      ((congrArg (finiteLevelCohomologyPullback ℓ f r a) (e.apply_symm_apply x)).trans hx)
  exact unitExtLift_inverseImage_eq_zero f _ _ (pullback_ext_eq_zero f R a _ hv)

end EtaleCohomology.Classical

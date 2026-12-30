/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantAction

/-!
# Pullback of the regular module in self-extension coordinates

The same comparison is used for an abelian right action and for the
transport of the boundary pairing in the duality universe.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Stacks.ExtUnitAction

namespace EtaleCohomology.Classical

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R]

/-- Cohomological pullback of a regular coefficient class is inverse image
of self-extensions conjugated by the constant sheaf comparison. -/
theorem pullback_regular_ext (i : ℕ) (x : etaleCohomology X R (regularCoefficient X R) i) :
    (etaleConstantModuleExtCohomologyEquiv Y R (regularCoefficient Y R) i).symm
      (etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) i x) =
    let e := (etalePullbackConstantIso f R).app (ModuleCat.of R R)
    sandwich e.inv
      (((etaleConstantModuleExtCohomologyEquiv X R
          (regularCoefficient X R) i).symm x).mapExactFunctor
          (etalePullback f R)) e.hom := by
  let M := ModuleCat.of R R
  let L := etalePullback f R
  let e := (etalePullbackConstantIso f R).app M
  let E := etaleConstantModuleExtCohomologyEquiv X R (regularCoefficient X R) i
  let a := E.symm x
  apply (etaleConstantModuleExtCohomologyEquiv Y R (regularCoefficient Y R) i).injective
  rw [LinearEquiv.apply_symm_apply, sandwich, ← Ext.comp_assoc_of_third_deg_zero]
  have hn := etaleConstantModuleExtCohomologyEquiv_naturality Y R e.hom i
    ((Ext.mk₀ e.inv).comp (a.mapExactFunctor L) (zero_add i))
  have hp := etaleConstantModuleExtCohomologyEquiv_pullback f R (regularCoefficient X R) i a
  exact (hn.trans ((congrArg (fun z : etaleCohomology Y R (L.obj (regularCoefficient X R)) i =>
    cohomologyMap e.hom i z) hp).trans
      (congrArg (fun z : etaleCohomology X R (regularCoefficient X R) i =>
        etaleConstantCohomologyPullbackMap f R M i z) (E.apply_symm_apply x)))).symm

end EtaleCohomology.Classical

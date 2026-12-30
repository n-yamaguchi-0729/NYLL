/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
public import Nyll.EtaleCohomology.Sites.AbelianUniverse

/-!
# Comparison between constant module Ext and constant cohomology

In the source the unit and its coefficients are sheaves in the object
universe of the small étale site. The target is NYLL's original, smaller
coefficient cohomology group.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Cohomology.CoefficientLift

namespace EtaleCohomology.Classical

open scoped EtaleCohomology.Sites.AbelianUniverse

local instance liftPreservesSheafification (Z : Scheme.{u}) :
    Z.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  (etaleUlift_properties.{u, u, u + 1} Z).1

variable (Λ : Type) [CommRing Λ]

/-- Raising the coefficient universe on the abelian constant sheaf gives
the underlying sheaf of the constant rank-one module. -/
noncomputable def constantModuleUliftIso (Z : Scheme.{u}) :
    (sheafCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
      ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} Λ))) ≅
    (etaleModuleUnderlyingAbelian Z Λ).obj (constantModuleSheaf Λ Z.smallEtaleTopology) := by
  let V := forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}
  have : Z.smallEtaleTopology.PreservesSheafification V :=
    Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} Λ Z.smallEtaleTopology
  let e : AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (AddCommGrpCat.of (ULift.{u} Λ)) ≅
      V.obj (ModuleCat.of Λ (ULift.{u + 1} Λ)) :=
    AddEquiv.toAddCommGrpIso
      { toFun := fun x => ⟨x.down.down⟩
        invFun := fun x => ⟨⟨x.down⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  exact (constantCommuteCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).app
      (AddCommGrpCat.of (ULift.{u} Λ)) ≪≫
    (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso e ≪≫
    ((constantCommuteCompose Z.smallEtaleTopology V).app (ModuleCat.of Λ (ULift.{u + 1} Λ))).symm

-- Change the sheaf between the two comparison isomorphisms.
private noncomputable def transportCohomology
    {H K U V : Type*} [Add H] [Add K] [Add U] [Add V]
    (d : H ≃+ U) (j : U ≃+ V) (l : K ≃+ V) : H ≃+ K :=
  (d.trans j).trans l.symm

/-- Ext out of the unit with constant coefficients agrees with ordinary
cohomology in the smaller universe. -/
noncomputable def constantModuleExtAddEquiv (X : Scheme.{u}) (i : ℕ) :
    Ext.{u + 1} (constantModuleSheaf Λ X.smallEtaleTopology : EtaleModules.{u, 0} Λ X)
        (constantModuleSheaf Λ X.smallEtaleTopology) i ≃+
      Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} Λ))) i :=
  transportCohomology
    (extForgetSheafHAddEquiv Λ X (constantModuleSheaf Λ X.smallEtaleTopology) i)
    (sheafHIsoCongr.{u + 1, u + 1} (constantModuleUliftIso Λ X).symm i)
    (smallEtaleSheafHUliftAddEquiv X _ i)

end EtaleCohomology.Classical

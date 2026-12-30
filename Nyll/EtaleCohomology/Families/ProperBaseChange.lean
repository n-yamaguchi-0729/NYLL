/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleMatePlusProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstantReduction

/-!
# Proper base change on the edge section

For coefficients coming from a torsion module sheaf, apply proper
base change in the bounded below derived category. In particular this
establishes invertibility of the specific comparison appearing in the
square for the cohomological edge map.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z T : Scheme.{u}} (b : Z ⟶ Y) (g : X ⟶ Y) [IsProper g]
    (h : T ⟶ Z) (e : T ⟶ X) (sq : IsPullback e h g b)
    (Λ : Type) [CommRing Λ]

/-- The base change map used for Leray edge sections of a proper
family is invertible on all underlying torsion module sheaves. -/
theorem isIso_higherBaseChange_of_proper (M : EtaleModules.{u, 0} Λ X)
    (hM : IsTorsionEtaleModule Λ X M) (n : ℕ) :
    IsIso ((higherBaseChangeMapAb b g h e sq.w.symm n).app
      ((etaleModuleForgetAb.{u, 0} Λ X).obj M)) := by
  let F := etaleModuleForgetAb.{u, 0} Λ X
  let i : F.mapDerivedCategoryPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj (F.obj M) :=
    DerivedCategory.Plus.ι.preimageIso ((F.mapDerivedCategorySingleFunctor 0).app M)
  have h₁ := isIso_smallEtaleDerivedBaseChangeAb_app_of_isProper Λ b g h e sq _
    (isTorsionPlus_singleFunctor_obj Λ M hM)
  have h₂ := (NatTrans.isIso_app_iff_of_iso (smallEtaleDerivedBaseChangeAb b g h e sq.w.symm)
    i).mp h₁
  rw [isIso_higherBaseChangeMapAb_app_iff]
  exact Functor.map_isIso _ _

end EtaleCohomology.Families

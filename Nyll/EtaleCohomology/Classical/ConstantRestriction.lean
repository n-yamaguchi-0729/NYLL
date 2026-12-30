/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.SchemePullback
public import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Nyll.EtaleCohomology.Classical.ExtMapComparison
import Nyll.EtaleCohomology.Sites.CoefficientInverseImage
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Restriction of constant coefficients in the two universes

A restriction theorem for Ext out of the constant module sheaf in the
object universe implies the corresponding theorem for the actual abelian
restriction map used by NYLL. First forget the module structure using the
Ext comparison of Stacks. Then lower the coefficient universe. For this step
it suffices to compare inverse images on the two constant endpoint sheaves.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.ExtAdjunction Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
open Stacks.Cohomology.CoefficientLift EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology.Classical

open scoped EtaleCohomology.Sites.AbelianUniverse

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ]

private theorem mapExt_of_module (M : EtaleModules.{u, 0} Λ X) (i : ℕ) :
    let A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    let B := (etaleModuleUnderlyingAbelian X Λ).obj M
    let g := (etaleAbelianInverseImage.{u, 0} f).mapExtAddHom A B i
    (Function.Injective (etaleModuleExtRestriction Λ f M i) → Function.Injective g) ∧
    (Function.Surjective (etaleModuleExtRestriction Λ f M i) → Function.Surjective g) := by
  let F := etaleAbelianInverseImage.{u, 0} f
  let B := (etaleModuleUnderlyingAbelian X Λ).obj M
  let a := ((etaleAbelianInverseImageConstantIso.{u, 0} f).app
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv
  let b := (etaleModuleUnderlyingAbelianInverseImageIso Λ f).hom.app M
  let eX := extForgetSheafHAddEquiv Λ X M i
  let eY := extForgetSheafHAddEquiv Λ Y ((etaleModuleInverseImage.{u, 0} Λ f).obj M) i
  have ha := precomp_mk₀_bijective_of_isIso (Z := F.obj B) a i
  have hb := postcomp_mk₀_bijective_of_isIso
    (X := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))) b i
  refine injective_surjective_of_comparison _ _ eX.symm _ eX.symm.bijective
    (eY.symm.bijective.comp (hb.comp ha)) ?_
  intro x
  apply eY.injective
  rw [Function.comp_apply, eY.apply_symm_apply]
  have h := extForgetSheafH_etaleModuleExtRestriction Λ f M (eX.symm x)
  have hx : extForgetSheafH Λ X M i (eX.symm x) = x := eX.apply_symm_apply x
  rw [hx] at h
  exact h

attribute [local instance] liftPreservesSheafification

local instance (Z : Scheme.{u}) :
    (sheafCompose Z.smallEtaleTopology
      AddCommGrpCat.uliftFunctor.{u + 1, u}).PreservesInjectiveObjects :=
  (etaleUlift_properties.{u, u, u + 1} Z).2

local instance restrictionGrothendieck (Z : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} Z AddCommGrpCat.{u}

local instance (Z : Scheme.{u}) :
    (sheafCompose Z.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).Additive :=
  ⟨by intros; rfl⟩

local instance (Z : Scheme.{u}) :
    PreservesFiniteLimits (sheafCompose Z.smallEtaleTopology
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  uliftSheafCompose_preservesFiniteLimits.{u, u + 1} _

local instance (Z : Scheme.{u}) :
    PreservesFiniteColimits (sheafCompose Z.smallEtaleTopology
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  uliftSheafCompose_preservesFiniteColimits.{u, u + 1} _

/-- Compare restriction with constant coefficients to the module-valued
restriction in Stacks, retaining injectivity and surjectivity separately. -/
theorem constantCohomologyPullback_of_etaleModuleExtRestriction (i : ℕ) :
    let r := etaleModuleExtRestriction Λ f (constantModuleSheaf Λ X.smallEtaleTopology) i
    let s := constantCohomologyPullback f (AddCommGrpCat.of (ULift.{u} Λ)) i
    (Function.Injective r → Function.Injective s) ∧
    (Function.Surjective r → Function.Surjective s) := by
  let V := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let P := sheafCompose X.smallEtaleTopology V
  let Q := sheafCompose Y.smallEtaleTopology V
  let F := etaleAbelianPullback f
  let G := etaleAbelianInverseImage.{u, 0} f
  let a := AddCommGrpCat.of (ULift.{u} ℤ)
  let b := AddCommGrpCat.of (ULift.{u} Λ)
  let A := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj a
  let B := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj b
  let h := etaleAbelianPullbackPushforwardAdjunction f
  let h' := etaleAbelianInverseImageDirectImageAdj.{u, 0} f
  let τ : P ⋙ G ⟶ F ⋙ Q :=
    Sites.coefficientInverseImageComparison (smallEtaleBaseChange f) V h h'
  have hτ (M : AddCommGrpCat.{u}) :
      IsIso (τ.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M)) :=
    Sites.isIso_coefficientInverseImageComparison_constant (smallEtaleBaseChange f) V h h'
      terminalIsTerminal
      (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ X.Etale)) M
  have : IsIso (τ.app A) := hτ a
  have : IsIso (τ.app B) := hτ b
  have hcomp := mapExt_of_comparison.{u, u, u + 1, u + 1} F G P Q τ (A := A) (B := B)
    (constantSheafUliftIso.{u, u + 1} X.smallEtaleTopology) (constantModuleUliftIso Λ X) i
    (Functor.mapExt_bijective_of_preservesInjectiveObjects.{u, u + 1} P A B i)
    (Functor.mapExt_bijective_of_preservesInjectiveObjects.{u, u + 1} Q (F.obj A) (F.obj B) i)
  have hm := mapExt_of_module f Λ (constantModuleSheaf Λ X.smallEtaleTopology) i
  let A' := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj a
  have ha := precomp_mk₀_bijective_of_isIso.{u} (Z := F.obj B)
    ((etaleAbelianPullbackConstantIso f).app a).inv i
  have hb := postcomp_mk₀_bijective_of_isIso.{u} (X := A')
    ((etaleAbelianPullbackConstantIso f).app b).hom i
  exact ⟨fun hi => hb.injective.comp (ha.injective.comp (hcomp.1 (hm.1 hi))),
    fun hs => hb.surjective.comp (ha.surjective.comp (hcomp.2 (hm.2 hs)))⟩

end EtaleCohomology.Classical

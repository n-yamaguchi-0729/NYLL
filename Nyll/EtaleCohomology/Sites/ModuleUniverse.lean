/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ModuleExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift

/-!
# Changing the universe of étale module coefficients

NYLL uses modules over the lifted ring, while the geometric duality
theorems use larger modules over the original ring. Restriction along
the ring isomorphism followed by the universe lift induces a fully
faithful exact functor. It takes the constant free module of rank one
to the corresponding unit in the larger universe.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Cohomology.CoefficientLift

namespace EtaleCohomology.Sites

private theorem W_of_W_forget {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {A B : Type*} [Category* A] [Category* B] (V : A ⥤ B)
    [HasSheafify J A] [HasSheafify J B] [J.HasSheafCompose V]
    [V.ReflectsIsomorphisms] [J.PreservesSheafification V]
    {P Q : Cᵒᵖ ⥤ A} (f : P ⟶ Q) (h : J.W (Functor.whiskerRight f V)) : J.W f := by
  rw [J.W_iff] at h ⊢
  let e := sheafComposeNatIso J V (sheafificationAdjunction J A) (sheafificationAdjunction J B)
  have : IsIso ((sheafCompose J V).map ((presheafToSheaf J A).map f)) :=
    (NatIso.isIso_map_iff e f).mp h
  exact isIso_of_reflects_iso _ (sheafCompose J V)

variable (X : Scheme.{u}) (Λ : Type) [CommRing Λ]

local instance : HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  etaleSheaves_hasSheafify_of_univLE.{u, u + 1} X

local instance :
    X.smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  (etaleUlift_properties.{u, u, u + 1} X).1

/-- A module over a lifted ring as a larger module over the original ring. -/
abbrev moduleUniverseLift : ModuleCat.{u} (ULift.{u} Λ) ⥤ ModuleCat.{u + 1} Λ :=
  ModuleCat.restrictScalars.{u} (ULift.ringEquiv : ULift.{u} Λ ≃+* Λ).symm.toRingHom ⋙
    ModuleCat.uliftFunctor.{u + 1, u} Λ

instance : X.smallEtaleTopology.HasSheafCompose (moduleUniverseLift.{u} Λ) where
  isSheaf P h := by
    let v := forget₂ (ModuleCat.{u} (ULift.{u} Λ)) AddCommGrpCat.{u}
    let V := forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}
    have : ReflectsLimitsOfSize.{u, u + 1} V :=
      reflectsLimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} V
    apply Presheaf.isSheaf_of_isSheaf_comp X.smallEtaleTopology (P ⋙ moduleUniverseLift.{u} Λ) V
    have hv : Presheaf.IsSheaf X.smallEtaleTopology (P ⋙ v) :=
      GrothendieckTopology.HasSheafCompose.isSheaf _ h
    exact GrothendieckTopology.HasSheafCompose.isSheaf
      (F := AddCommGrpCat.uliftFunctor.{u + 1, u}) _ hv

instance : X.smallEtaleTopology.PreservesSheafification (moduleUniverseLift.{u} Λ) where
  le := by
    intro P Q f hf
    let v := forget₂ (ModuleCat.{u} (ULift.{u} Λ)) AddCommGrpCat.{u}
    let V := forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}
    have : X.smallEtaleTopology.PreservesSheafification v :=
      Sheaf.preservesSheafification_of_adjunction _ (Adjunction.ofIsLeftAdjoint v)
    have : X.smallEtaleTopology.PreservesSheafification V :=
      Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} Λ X.smallEtaleTopology
    apply W_of_W_forget X.smallEtaleTopology V
      (Functor.whiskerRight f (moduleUniverseLift.{u} Λ))
    exact X.smallEtaleTopology.W_of_preservesSheafification
      AddCommGrpCat.uliftFunctor.{u + 1, u} _
        (X.smallEtaleTopology.W_of_preservesSheafification v f hf)

/-- The change of coefficient universe on the small étale site. -/
abbrev moduleSheafLift :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} Λ)) ⥤ EtaleModules.{u, 0} Λ X :=
  sheafCompose X.smallEtaleTopology (moduleUniverseLift.{u} Λ)

instance : (moduleSheafLift X Λ).Additive := ⟨by intros; rfl⟩

local instance : PreservesFiniteLimits (sheafCompose X.smallEtaleTopology
    AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  uliftSheafCompose_preservesFiniteLimits.{u, u + 1} _

local instance : PreservesFiniteColimits (sheafCompose X.smallEtaleTopology
    AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  uliftSheafCompose_preservesFiniteColimits.{u, u + 1} _

instance : PreservesFiniteLimits (moduleSheafLift X Λ) := by
  let V := etaleModuleUnderlyingAbelian X Λ
  let v := Classical.forgetCoefficients.{u + 1, u, u, u}
    (J := X.smallEtaleTopology) (R := ULift.{u} Λ)
  have : v.IsRightAdjoint :=
    Classical.forgetCoefficientsRightAdjoint.{u + 1, u, u, u} (ULift.{u} Λ) X.smallEtaleTopology
  have : PreservesFiniteLimits (moduleSheafLift X Λ ⋙ V) :=
    inferInstanceAs (PreservesFiniteLimits
      (v ⋙ sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}))
  exact preservesFiniteLimits_of_reflects_of_preserves _ V

instance : PreservesFiniteColimits (moduleSheafLift X Λ) := by
  let V := etaleModuleUnderlyingAbelian X Λ
  let v := Classical.forgetCoefficients.{u + 1, u, u, u}
    (J := X.smallEtaleTopology) (R := ULift.{u} Λ)
  have : v.IsLeftAdjoint :=
    Classical.forgetCoefficientsLeftAdjoint.{u + 1, u, u, u} (ULift.{u} Λ) X.smallEtaleTopology
  have : PreservesFiniteColimits (moduleSheafLift X Λ ⋙ V) :=
    inferInstanceAs (PreservesFiniteColimits
      (v ⋙ sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}))
  exact preservesFiniteColimits_of_reflects_of_preserves _ V

/-- The lifted free rank-one constant sheaf is the ordinary unit sheaf. -/
def moduleSheafLiftUnitIso :
    (moduleSheafLift X Λ).obj
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} Λ))).obj
        (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ))) ≅
      constantModuleSheaf Λ X.smallEtaleTopology := by
  let A := ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ)
  let e : (moduleUniverseLift.{u} Λ).obj A ≅ ModuleCat.of Λ (ULift.{u + 1} Λ) :=
    LinearEquiv.toModuleIso
      { toFun := fun x => ⟨x.down.down⟩
        invFun := fun x => ⟨⟨x.down⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact (constantCommuteCompose X.smallEtaleTopology (moduleUniverseLift.{u} Λ)).app A ≪≫
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).mapIso e

end EtaleCohomology.Sites

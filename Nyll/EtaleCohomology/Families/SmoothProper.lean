/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
public import Nyll.EtaleCohomology.Families.Sections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TorsionVanishingBound

/-!
# Finite local systems in a smooth proper family

Apply smooth proper base change with a finite coefficient ring.
An integer killing the ring kills every stalk. For constant
coefficients identify the underlying abelian sheaf with the
higher direct image used by the cohomological edge map.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.Cohomology.GlobalSections
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
    (Λ : Type) [CommRing Λ] {N : ℕ}

local instance moduleSheafification (Z : Scheme.{u}) :
    HasSheafify Z.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  etaleModules_hasSheafify.{u, 0} Λ Z

/-- Forgetting coefficients in a ring killed by `N` gives a sheaf killed by `N`. -/
theorem nsmul_id_forget (hΛ : (N : Λ) = 0) (M : EtaleModules.{u, 0} Λ X) :
    N • 𝟙 ((etaleModuleForget Λ X).obj M) = 0 := by
  apply (Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).mp
  intro U x
  have h (a : M.obj.obj (Opposite.op U)) : N • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  exact h x

/-- A lisse torsion module sheaf with invertible exponent on the
total space has lisse direct images in all degrees. -/
theorem lisse_higherDirectImage [Smooth g] [IsProper g] [IsNoetherianRing Λ]
    (hN : 0 < N) (hu : IsUnit (N : Γ(X, ⊤))) (hΛ : (N : Λ) = 0)
    (M : EtaleModules.{u, 0} Λ X)
    (hM : IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} X.smallEtaleTopology Λ M)
    (i : ℕ) :
    IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} Y.smallEtaleTopology Λ
      (((etaleModuleDirectImage.{u, 0} Λ g).rightDerived i).obj M) := by
  refine isFiniteTypeLocallyConstantModuleSheaf_rightDerived_of_smooth_of_isProper g Λ M hM ?_ i
  intro x
  refine ⟨N, hN, ringChar_residueField_eq_zero_or_coprime_of_isUnit N hu x, ?_⟩
  intro a
  simpa using ConcreteCategory.congr_hom (Scheme.nsmul_id_obj_eq_zero (smallEtaleStalkAb x.hom)
    (nsmul_id_forget Λ hΛ M)) a

/-- In particular the constant unit over a finite ring of invertible
characteristic gives a finite local system in every degree. -/
theorem lisse_higherDirectImage_constant [Smooth g] [IsProper g] [Finite Λ]
    (hN : 0 < N) (hu : IsUnit (N : Γ(X, ⊤))) (hΛ : (N : Λ) = 0) (i : ℕ) :
    IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0} Y.smallEtaleTopology Λ
      (((etaleModuleDirectImage.{u, 0} Λ g).rightDerived i).obj
        (constantModuleSheaf Λ X.smallEtaleTopology)) := by
  apply lisse_higherDirectImage g Λ hN hu hΛ
  exact isFiniteTypeLocallyConstantModuleSheaf_of_constant X.smallEtaleTopology Λ
    (E := ModuleCat.of Λ (ULift.{u + 1} Λ))
    (inferInstanceAs (Module.Finite Λ (ULift.{u + 1} Λ))) (Iso.refl _)

/-- Comparison with the direct image of the actual finite coefficients
after lifting the value universe. -/
noncomputable def higherDirectImageForgetIso (i : ℕ) :
    (etaleModuleForget Λ Y).obj (((etaleModuleDirectImage.{u, 0} Λ g).rightDerived i).obj
      (constantModuleSheaf Λ X.smallEtaleTopology)) ≅
    ((smallEtalePushforwardAb g).rightDerived i).obj
      ((sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} Λ)))) :=
  (rightDerivedEtaleModuleDirectImageForgetIso Λ g i).app _ ≪≫
    ((smallEtalePushforwardAb g).rightDerived i).mapIso (Classical.constantModuleUliftIso Λ X).symm

end EtaleCohomology.Families

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.SmoothProper
public import Nyll.EtaleCohomology.Families.LiftedConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ZModGeometricFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantLimitCategory

/-!
# Local systems of fibre cohomology

Use the bounded site only for the fundamental group equivalence.
The source of the comparison below is the abelian sheaf obtained from
the original coefficient lift. This allows maps across different
finite levels without changing the category of coefficients.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.Cohomology.GlobalSections
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable (B : BigEtaleSite.{u}) (Y : B.Scheme) {X : Scheme.{u}} (g : X ⟶ Y.obj)

/-- The finite, locally constant abelian sheaves on a bounded small étale site. -/
abbrev FiniteLocalSystem :=
  (isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
    (SmallEtale.topology B Y.obj Y.property)).FullSubcategory

/-- The underlying abelian higher direct image, in the category used by
the equivalence with finite continuous representations. -/
abbrev directImageSheaf (i : ℕ) :=
  liftedConstant X ⋙ (smallEtalePushforwardAb g).rightDerived i ⋙
    toBoundedSite B Y AddCommGrpCat.{u + 1}

variable [Smooth g] [IsProper g] (N : ℕ) [NeZero N] (hu : IsUnit (N : Γ(X, ⊤)))

include hu in
/-- For every invertible exponent, the higher direct images with cyclic
coefficients are finite locally constant abelian sheaves. -/
theorem finiteLocallyConstant_directImage (i : ℕ) :
    isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
      (SmallEtale.topology B Y.obj Y.property)
      ((directImageSheaf B Y g i).obj (AddCommGrpCat.of (ULift.{u} (ZMod N)))) := by
  have h := lisse_higherDirectImage_constant g (ZMod N) (NeZero.pos N) hu (ZMod.natCast_self N) i
  have ht := isFiniteLocallyConstant_toBoundedSite_forgetZMod (B := B) (X := Y)
    (ℓ := N) h
  exact IsFiniteLocallyConstant.of_iso _ ((toBoundedSite B Y AddCommGrpCat.{u + 1}).mapIso
    (higherDirectImageForgetIso g (ZMod N) i)) ht

/-- The finite local system in a given degree, formed using an actual
higher direct image and the original lifted cyclic coefficients. -/
def fibreLocalSystem (i : ℕ) : FiniteLocalSystem B Y :=
  ⟨_, finiteLocallyConstant_directImage B Y g N hu i⟩

end EtaleCohomology.Families

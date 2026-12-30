/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ActionPullback

/-!
# Cup with an ambient finite class on a fibre

Conjugating the pulled back extension by the constant-sheaf
isomorphism gives the right cup action on finite cohomology.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Stacks.ExtUnitAction

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ r : ℕ)

/-- The abelian extension acting on the right by a given finite class. -/
def finiteRightAction (j : ℕ) (y : finiteLevelCohomology X ℓ r j) :
    Ext.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (ellPowerCoefficients ℓ r))
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (ellPowerCoefficients ℓ r)) j :=
  constantAbelianAction X (ULift.{u} (ZMod (ℓ ^ (r + 1)))) j
    ((finiteLevelConstantModuleEquiv X ℓ r j).symm y)

/-- Yoneda description of the actual finite coefficient cup action. -/
theorem finiteLevelCup_eq_comp {i j k : ℕ} (h : i + j = k)
    (x : finiteLevelCohomology X ℓ r i) (y : finiteLevelCohomology X ℓ r j) :
    finiteLevelCup X ℓ r i j k h x y = Ext.comp x (finiteRightAction X ℓ r j y) h := by
  let E := finiteLevelConstantModuleEquiv X ℓ r i
  obtain ⟨a, rfl⟩ := E.surjective x
  rw [finiteLevelCup_apply, AddEquiv.symm_apply_apply]
  exact constantAbelianAction_cup X (ULift.{u} (ZMod (ℓ ^ (r + 1)))) h a
    ((finiteLevelConstantModuleEquiv X ℓ r j).symm y)

variable [Fact ℓ.Prime] {Y : Scheme.{u}}

/-- Naturality of the full self-extension, including both endpoints. -/
theorem finiteRightAction_pullback (f : Y ⟶ X) (j : ℕ) (y : finiteLevelCohomology X ℓ r j) :
    finiteRightAction Y ℓ r j (finiteLevelCohomologyPullback ℓ f r j y) =
      let v := (etaleAbelianPullbackConstantIso f).app (ellPowerCoefficients ℓ r)
      sandwich v.inv ((finiteRightAction X ℓ r j y).mapExactFunctor
        (etaleAbelianPullback f)) v.hom := by
  obtain ⟨z, rfl⟩ := (finiteLevelConstantModuleEquiv X ℓ r j).surjective y
  rw [← finiteLevelConstantModuleEquiv_pullback]
  simp only [finiteRightAction, AddEquiv.symm_apply_apply]
  exact constantAbelianAction_pullback f (ULift.{u} (ZMod (ℓ ^ (r + 1)))) j z

end EtaleCohomology.Classical

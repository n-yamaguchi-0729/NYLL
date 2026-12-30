/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.UnitCupComparison
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing

/-!
# The finite cup product as a Yoneda product in the duality category

The additive comparison is obtained by undoing the transport used to
define NYLL's product before applying the change of coefficient universe.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ r : ℕ)

/-- The comparison identifies cup with Yoneda composition in all degrees. -/
theorem finiteLevelYonedaEquiv_cup {a b c : ℕ} (h : a + b = c)
    (x : finiteLevelCohomology X ℓ r a) (y : finiteLevelCohomology X ℓ r b) :
    finiteLevelYonedaEquiv X ℓ r c (finiteLevelCup X ℓ r a b c h x y) =
      (finiteLevelYonedaEquiv X ℓ r a x).comp (finiteLevelYonedaEquiv X ℓ r b y) h := by
  rw [finiteLevelCup_apply]
  let Λ := ZMod (ℓ ^ (r + 1))
  let f := finiteLevelConstantModuleEquiv X ℓ r
  let u := (f a).symm x
  let v := (f b).symm y
  exact (congrArg (unitCohomologyYonedaEquiv X Λ c) ((f c).symm_apply_apply
    (etaleCohomologyCup X (ULift.{u} Λ) (liftedUnitSheaf X Λ) a b c h u v))).trans
      (unitCohomologyYonedaEquiv_cup X Λ h u v)

/-- Perfect Yoneda duality separates every finite-level class on the left. -/
theorem finiteLevelCup_eq_zero_left_of_duality {a b c : ℕ} (h : a + b = c)
    {t : Ext.{u + 1} (unitAtLevel X ℓ r) (unitAtLevel X ℓ r) c →+ ZMod (ℓ ^ (r + 1))}
    (ht : Ext.IsDualityPerfect (unitAtLevel X ℓ r) (unitAtLevel X ℓ r) c t
      (unitAtLevel X ℓ r))
    (x : finiteLevelCohomology X ℓ r a) (hx : ∀ y, finiteLevelCup X ℓ r a b c h x y = 0) :
    x = 0 := by
  apply (finiteLevelYonedaEquiv X ℓ r a).injective
  rw [map_zero]
  apply (ht a b h).injective
  rw [map_zero]
  apply AddMonoidHom.ext
  intro y
  obtain ⟨z, rfl⟩ := (finiteLevelYonedaEquiv X ℓ r b).surjective y
  rw [Ext.dualityPairing_apply, ← finiteLevelYonedaEquiv_cup, hx, map_zero, map_zero]
  rfl

end EtaleCohomology.Classical

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LiftedUnit
public import Nyll.EtaleFundamentalGroups.Cohomology.SchemePullback
import Nyll.EtaleCohomology.Classical.ExtPullbackSquare

/-!
# Pullback on cohomology before and after lifting the coefficients

This is a comparison of the maps themselves. In particular it applies
to the image in a fibre and to the reductions between finite levels.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open Stacks.Cohomology.CoefficientLift EtaleFundamentalGroups.Cohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] liftSheafification

local instance liftAdditive (T : Scheme.{u}) :
    (sheafCompose T.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).Additive :=
  ⟨by intros; rfl⟩

local instance liftLimits (T : Scheme.{u}) :
    PreservesFiniteLimits (sheafCompose T.smallEtaleTopology
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  uliftSheafCompose_preservesFiniteLimits.{u, u + 1} _

local instance liftColimits (T : Scheme.{u}) :
    PreservesFiniteColimits (sheafCompose T.smallEtaleTopology
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  uliftSheafCompose_preservesFiniteColimits.{u, u + 1} _

-- Compute the map underlying the comparison once, before either
-- coefficient sheaf is specialized to a constant sheaf.
private theorem liftSheafH_apply (T : Scheme.{u})
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (x : Sheaf.H.{u} F n) :
    smallEtaleSheafHUliftAddEquiv T F n x =
      (Ext.mk₀ (constantSheafUliftIso.{u, u + 1} T.smallEtaleTopology).hom).comp
        (x.mapExactFunctor (sheafCompose T.smallEtaleTopology
          AddCommGrpCat.uliftFunctor.{u + 1, u})) (zero_add n) := rfl

variable {X Y : Scheme.{u}}

/-- Lifting the coefficients intertwines the original cohomological
pullback with the pullback used for the Leray edge map. -/
theorem lift_constantCohomologyPullback (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (n : ℕ)
    (x : Sheaf.H.{u} ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A) n) :
    smallEtaleSheafHUliftAddEquiv X _ n (constantCohomologyPullback f A n x) =
      etaleCohomologyPullback f ((liftedConstantPullback f).app A) n
        (smallEtaleSheafHUliftAddEquiv Y _ n x) := by
  have hc : (liftedConstantPullback f).app A =
      (liftComparison f).app ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≫
        (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).map
          ((etaleAbelianPullbackConstantIso f).hom.app A) := by
    simp only [liftedConstantPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
      Functor.whiskerRight_app]
  rw [hc, liftSheafH_apply, liftSheafH_apply, etaleCohomologyPullback_apply]
  let V := AddCommGrpCat.uliftFunctor.{u + 1, u}
  let P := sheafCompose Y.smallEtaleTopology V
  let Q := sheafCompose X.smallEtaleTopology V
  have h := Classical.mapExactFunctor_pullback_square.{u, u, u + 1, u + 1}
    (etaleAbelianPullback f) (smallEtalePullbackAb f) P Q (liftComparison f)
    (constantSheafUliftIso.{u, u + 1} Y.smallEtaleTopology).hom
    (constantSheafUliftIso.{u, u + 1} X.smallEtaleTopology).hom
    ((etaleAbelianPullbackConstantIso f).inv.app (AddCommGrpCat.of (ULift.{u} ℤ)))
    ((smallEtalePullbackAbConstantIso f).inv.app (AddCommGrpCat.of (ULift.{u + 1} ℤ)))
    (liftedUnit_pullback f) ((etaleAbelianPullbackConstantIso f).hom.app A) x
  exact h

end EtaleCohomology.Families

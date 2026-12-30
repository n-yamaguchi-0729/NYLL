/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LiftedComposition
public import Nyll.EtaleCohomology.Families.LiftedCohomology
public import Nyll.EtaleCohomology.Families.Sections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.FrobeniusComparison

/-!
# Returning from lifted coefficients to the original fibre

For a map of the fibre over the total space, the action constructed
on the pulled-back sheaf becomes the ordinary pullback on cohomology
with constant coefficients in the original universe.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology EtaleFundamentalGroups.Cohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X T : Scheme.{u}} (p : T ⟶ X) (i : ℕ) (A : AddCommGrpCat.{u})

/-- The coefficient comparison on fibre cohomology, from the inverse
image of a lifted constant sheaf to the original coefficient group. -/
def fibreCoefficientEquiv :
    Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj ((liftedConstant X).obj A)) i ≃+
      Sheaf.H.{u} ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj A) i :=
  (((extFunctorObj (sectionSource T) i).mapIso
    (asIso ((liftedConstantPullback p).app A))).addCommGroupIsoToAddEquiv).trans
    (smallEtaleSheafHUliftAddEquiv T _ i).symm

private theorem fibreCoefficientEquiv_lift (x : Sheaf.H.{u + 1}
    ((smallEtalePullbackAb p).obj ((liftedConstant X).obj A)) i) :
    smallEtaleSheafHUliftAddEquiv T _ i (fibreCoefficientEquiv p i A x) =
      x.comp (Ext.mk₀ ((liftedConstantPullback p).app A)) (add_zero i) :=
  AddEquiv.apply_symm_apply _ _

/-- The comparison respects maps of coefficient groups. -/
theorem fibreCoefficientEquiv_naturality (D : AddCommGrpCat.{u}) (a : A ⟶ D)
    (x : Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj ((liftedConstant X).obj A)) i) :
    fibreCoefficientEquiv p i D
        (x.comp (Ext.mk₀ ((smallEtalePullbackAb p).map ((liftedConstant X).map a))) (add_zero i)) =
      Sheaf.H.map ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).map a) i
        (fibreCoefficientEquiv p i A x) := by
  apply (smallEtaleSheafHUliftAddEquiv T _ i).injective
  rw [fibreCoefficientEquiv_lift, Stacks.ArtinSchreier.smallEtaleSheafHUliftAddEquiv_map,
    fibreCoefficientEquiv_lift]
  have h := (liftedConstantPullback p).naturality a
  rw [Functor.comp_map] at h
  change _ = (x.comp (Ext.mk₀ ((liftedConstantPullback p).app A)) (add_zero i)).comp
    (Ext.mk₀ ((liftedConstant T).map a)) (add_zero i)
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀]

/-- A morphism of the fibre acts on original cohomology by pullback. -/
theorem fibreCoefficientEquiv_pullback (f : T ⟶ T) (w : p = f ≫ p)
    (x : Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj ((liftedConstant X).obj A)) i) :
    fibreCoefficientEquiv p i A
        (etaleCohomologyPullback f ((smallEtalePullbackAbComp' f p p w).hom.app _) i x) =
      constantCohomologyPullback f A i (fibreCoefficientEquiv p i A x) := by
  apply (smallEtaleSheafHUliftAddEquiv T _ i).injective
  rw [fibreCoefficientEquiv_lift, lift_constantCohomologyPullback, fibreCoefficientEquiv_lift,
    etaleCohomologyPullback_comp_mk₀, etaleCohomologyPullback_mk₀_comp, liftedConstantPullback_comp]

end EtaleCohomology.Families

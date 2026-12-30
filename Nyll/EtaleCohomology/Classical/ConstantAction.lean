/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtAction
public import Nyll.EtaleCohomology.Classical.FiniteLevelCupPullback
public import Nyll.EtaleCohomology.Classical.CupCoefficientSource

/-!
# Right cup action on the underlying abelian sheaf

A class with constant ring coefficients defines a self-extension of the
underlying constant abelian sheaf. Cup on the right agrees with the
action of this extension. Its two endpoints use the same constant
coefficient comparison, so the description is natural in the scheme.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Stacks.ExtUnitAction

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (R : Type u) [CommRing R]

/-- The étale sheaf of regular modules, before changing universes. -/
abbrev regularCoefficient :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj (ModuleCat.of R R)

/-- A module cohomology class as a self-extension of the underlying
constant abelian sheaf. -/
def constantAbelianAction (j : ℕ) (y : etaleCohomology X R (regularCoefficient X R) j) :
    Ext.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of R))
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of R)) j :=
  let E := etaleConstantModuleExtCohomologyEquiv X R (regularCoefficient X R) j
  let e := (etaleConstantModuleForgetIso X R).app (ModuleCat.of R R)
  sandwich e.inv ((E.symm y).mapExactFunctor
    (forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R))) e.hom

-- Compute the effect of the coefficient isomorphism on cohomology
-- before specializing the exact functor or the site.
private theorem transported_action
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [HasExt.{u} C]
    {J : GrothendieckTopology D} [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    (F : C ⥤ Sheaf J AddCommGrpCat.{u}) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {A : C} {V : Sheaf J AddCommGrpCat.{u}}
    (z : (constantSheaf J AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F.obj A)
    (e : F.obj A ≅ V) {i j k : ℕ} (h : i + j = k)
    (a : Ext.{u} A A i) (b : Ext.{u} A A j)
    (x : Sheaf.H.{u} (F.obj A) i) (y : Sheaf.H.{u} (F.obj A) k)
    (hx : x = (Ext.mk₀ z).comp (a.mapExactFunctor F) (zero_add i))
    (hy : y = (Ext.mk₀ z).comp ((a.comp b h).mapExactFunctor F) (zero_add k)) :
    ((Sheaf.functorH J k).mapIso e).addCommGroupIsoToAddEquiv y =
      Ext.comp (((Sheaf.functorH J i).mapIso e).addCommGroupIsoToAddEquiv x)
        (sandwich e.inv (b.mapExactFunctor F) e.hom) h := by
  have hmap {n : ℕ} (t : Ext.{u} A A n) :
      ((Sheaf.functorH J n).mapIso e).addCommGroupIsoToAddEquiv
          ((Ext.mk₀ z).comp (t.mapExactFunctor F) (zero_add n)) =
        sandwich z (t.mapExactFunctor F) e.hom := by
    rw [sandwich, ← Ext.comp_assoc_of_third_deg_zero]
    rfl
  rw [hx, hy, hmap, hmap]
  exact sandwich_mapExactFunctor_comp F z e a b h

/-- The right cup action is the action of the transported extension. -/
theorem constantAbelianAction_cup {i j k : ℕ} (h : i + j = k)
    (x : etaleCohomology X R (regularCoefficient X R) i)
    (y : etaleCohomology X R (regularCoefficient X R) j) :
    etaleConstantCohomologyForgetEquiv R (X := X) (ModuleCat.of R R) k
        (etaleCohomologyCup X R (regularCoefficient X R) i j k h x y) =
      (etaleConstantCohomologyForgetEquiv R (X := X) (ModuleCat.of R R) i x).comp
        (constantAbelianAction X R j y) h := by
  let A := regularCoefficient X R
  let E := etaleConstantModuleExtCohomologyEquiv X R A i
  let a := E.symm x
  let b := (etaleConstantModuleExtCohomologyEquiv X R A j).symm y
  exact transported_action (J := X.smallEtaleTopology)
    (forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R))
    (etaleConstantIntegerHom X R) ((etaleConstantModuleForgetIso X R).app (ModuleCat.of R R))
    h a b x (etaleCohomologyCup X R A i j k h x y)
    ((E.apply_symm_apply x).symm.trans (etaleConstantModuleExtCohomologyEquiv_forget X R A i a))
    ((etaleCohomologyCup_apply X R A i j k h x y).trans
      (etaleConstantModuleExtCohomologyEquiv_forget X R A k (a.comp b h)))

end EtaleCohomology.Classical

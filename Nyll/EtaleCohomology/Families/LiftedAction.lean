/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.LiftedCohomology
public import Nyll.EtaleCohomology.Classical.FiniteRightAction

/-!
# Changing the universe of a finite cup action

We use the action of the extension on the total space after changing
universes. The coefficient comparison is needed only at constant
sheaves. No invertibility of the change of universe square at arbitrary
sheaves is assumed.
-/

@[expose] public noncomputable section

universe u a b c d

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open Stacks.Cohomology.CoefficientLift EtaleFundamentalGroups.Cohomology
open Stacks.ExtUnitAction EtaleCohomology.Classical
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] liftSheafification liftAdditive liftLimits liftColimits

variable {X T : Scheme.{u}} (ℓ r : ℕ)

/-- The self-extension acting by the class on the total space. -/
def liftedRightAction (X : Scheme.{u}) (j : ℕ) (x : finiteLevelCohomology X ℓ r j) :
    Ext.{u + 1} ((liftedConstant X).obj (ellPowerCoefficients ℓ r))
      ((liftedConstant X).obj (ellPowerCoefficients ℓ r)) j :=
  (finiteRightAction X ℓ r j x).mapExactFunctor
    (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- The small-site comparison identifies finite cup with the action
of the lifted extension. -/
theorem liftedRightAction_cup {i j : ℕ}
    (z : finiteLevelCohomology T ℓ r i) (x : finiteLevelCohomology T ℓ r j) :
    smallEtaleSheafHUliftAddEquiv T _ (i + j) (finiteLevelCup T ℓ r i j (i + j) rfl z x) =
      (smallEtaleSheafHUliftAddEquiv T _ i z).comp (liftedRightAction ℓ r T j x) rfl := by
  let P := sheafCompose T.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}
  let A := (constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj (ellPowerCoefficients ℓ r)
  let a := (constantSheafUliftIso.{u, u + 1} T.smallEtaleTopology).hom
  rw [finiteLevelCup_eq_comp]
  have hc := sandwich_mapExactFunctor_comp.{u, u + 1} P a (Iso.refl (P.obj A))
    (z : Sheaf.H.{u} A i) (finiteRightAction T ℓ r j x) rfl
  simp only [Iso.refl_inv, Iso.refl_hom, sandwich, Ext.mk₀_id_comp, Ext.comp_mk₀_id] at hc
  exact hc

private theorem liftedSquare
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
    [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} C'] [HasExt.{d} D']
    (F : C ⥤ D) (G : C' ⥤ D') (P : C ⥤ C') (Q : D ⥤ D')
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (τ : P ⋙ G ⟶ F ⋙ Q) {A : C} {U : D} (e : F.obj A ≅ U)
    (v : G.obj (P.obj A) ⟶ Q.obj U) [IsIso v] (h : τ.app A ≫ Q.map e.hom = v)
    {i : ℕ} (x : Ext.{a} A A i) :
    (sandwich e.inv (x.mapExactFunctor F) e.hom).mapExactFunctor Q =
      sandwich (inv v) ((x.mapExactFunctor P).mapExactFunctor G) v := by
  have h' : τ.app A ≫ Q.map e.hom ≫ 𝟙 (Q.obj U) = G.map (𝟙 (P.obj A)) ≫ v := by
    rw [Category.comp_id, h, G.map_id, Category.id_comp]
  have hx := sandwich_mapExactFunctor_square.{a, b, c, d} F G P Q τ
    e (Iso.refl (P.obj A)) (Iso.refl (Q.obj U)) (asIso v) h' x
  simpa only [Iso.refl_inv, Iso.refl_hom, sandwich_id, asIso_inv, asIso_hom] using hx

private theorem liftedConstantPullback_eq (e : T ⟶ X) (A : AddCommGrpCat.{u}) :
    (liftComparison e).app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≫
        (sheafCompose T.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).map
          ((etaleAbelianPullbackConstantIso e).hom.app A) =
      (liftedConstantPullback e).app A := by
  simp only [liftedConstantPullback, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp,
    Functor.whiskerRight_app]

/-- Pulling the action to the geometric fibre conjugates it by the
comparison used in proper base change. -/
theorem liftedRightAction_pullback [Fact ℓ.Prime] (e : T ⟶ X)
    (j : ℕ) (x : finiteLevelCohomology X ℓ r j) :
    liftedRightAction ℓ r T j (finiteLevelCohomologyPullback ℓ e r j x) =
      let v := (liftedConstantPullback e).app (ellPowerCoefficients ℓ r)
      sandwich (inv v) ((liftedRightAction ℓ r X j x).mapExactFunctor
        (smallEtalePullbackAb e)) v := by
  unfold liftedRightAction
  rw [finiteRightAction_pullback]
  exact liftedSquare.{u, u, u + 1, u + 1}
    (etaleAbelianPullback e) (smallEtalePullbackAb e)
    (sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u})
    (sheafCompose T.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u})
    (liftComparison e) ((etaleAbelianPullbackConstantIso e).app (ellPowerCoefficients ℓ r))
    ((liftedConstantPullback e).app (ellPowerCoefficients ℓ r)) (liftedConstantPullback_eq e _)
    (finiteRightAction X ℓ r j x)

end EtaleCohomology.Families

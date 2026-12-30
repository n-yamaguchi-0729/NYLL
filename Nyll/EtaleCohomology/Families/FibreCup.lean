/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibreCohomology
public import Nyll.EtaleCohomology.Classical.FiniteLevelCup
import Nyll.EtaleCohomology.Families.LiftedAction
import Nyll.EtaleCohomology.Families.EdgeConjugate

/-!
# A relative cup operator on finite cohomology

For a class on the total space, the right cup operator on each fibre
is induced by a morphism of the higher direct images. The action uses
the original finite cup product on the fibre.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

-- Test an equality of sections after the base change isomorphism.
-- The two descriptions of the lifted class can be compared first.
private theorem section_eq_of_comp {C : Type*} [Category* C] {S U V W : C} {H : Type*}
    (p : V ⟶ W) [IsIso p] (a : U ⟶ V) (d : H → (S ⟶ W))
    {x : S ⟶ U} {y : S ⟶ V} {u v : H}
    (hy : y ≫ p = d u) (hu : u = v) (hv : d v = x ≫ a ≫ p) :
    y = x ≫ a := by
  apply (cancel_mono p).mp
  rw [hy, hu, hv, Category.assoc]

-- Express the action in terms of the same base change transformation
-- as evaluation, before choosing the degree of a cyclic coefficient or
-- specializing the base to a geometric point.
private theorem exists_constantAction {X Y : Scheme.{u}} (g : X ⟶ Y)
    (i : ℕ) {j : ℕ} (A : AddCommGrpCat.{u})
    (x : Ext.{u + 1} ((liftedConstant X).obj A) ((liftedConstant X).obj A) j) :
    ∃ φ : ((smallEtalePushforwardAb g).rightDerived i).obj ((liftedConstant X).obj A) ⟶
        ((smallEtalePushforwardAb g).rightDerived (i + j)).obj ((liftedConstant X).obj A),
    ∀ {Z T : Scheme.{u}} (b : Z ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X) (w : h ≫ b = e ≫ g)
      (z : Sheaf.H.{u + 1} ((liftedConstant T).obj A) i)
      (s : sectionSource Z ⟶ (smallEtalePullbackAb b).obj
        (((smallEtalePushforwardAb g).rightDerived i).obj ((liftedConstant X).obj A))),
      edgeMap h i ((liftedConstant T).obj A) z = s ≫ (constantBaseChange b g h e w i).app A →
      let v := (liftedConstantPullback e).app A
      edgeMap h (i + j) ((liftedConstant T).obj A)
        (z.comp (Stacks.ExtUnitAction.sandwich (inv v)
          (x.mapExactFunctor (smallEtalePullbackAb e)) v) rfl) =
      s ≫ (smallEtalePullbackAb b).map φ ≫ (constantBaseChange b g h e w (i + j)).app A := by
  obtain ⟨φ, hφ⟩ := exists_directImageAction_of_iso g i x
  exact ⟨φ, fun b h e w z s hs => hφ b h e w ((liftedConstantPullback e).app A) z s hs⟩

-- Compute the action on sections at a geometric point using its two
-- base change isomorphisms. Only the last step uses a cyclic group.
private theorem exists_fibreAction {X Y : Scheme.{u}} (g : X ⟶ Y)
    (i : ℕ) {j : ℕ} (A : AddCommGrpCat.{u})
    (x : Ext.{u + 1} ((liftedConstant X).obj A) ((liftedConstant X).obj A) j) :
    ∃ φ : ((smallEtalePushforwardAb g).rightDerived i).obj ((liftedConstant X).obj A) ⟶
        ((smallEtalePushforwardAb g).rightDerived (i + j)).obj ((liftedConstant X).obj A),
    ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] {T : Scheme.{u}}
      (b : Spec (.of Ω) ⟶ Y) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X) (w : h ≫ b = e ≫ g)
      [IsIso ((constantBaseChange b g h e w i).app A)]
      [IsIso ((constantBaseChange b g h e w (i + j)).app A)]
      (z : Sheaf.H.{u} ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj A) i)
      (y : Sheaf.H.{u} ((constantSheaf T.smallEtaleTopology AddCommGrpCat.{u}).obj A) (i + j))
      (d : Ext.{u + 1} ((liftedConstant T).obj A) ((liftedConstant T).obj A) j),
      let v := (liftedConstantPullback e).app A
      smallEtaleSheafHUliftAddEquiv T _ (i + j) y =
        (smallEtaleSheafHUliftAddEquiv T _ i z).comp d rfl →
      d = Stacks.ExtUnitAction.sandwich (inv v) (x.mapExactFunctor (smallEtalePullbackAb e)) v →
      fibreEquiv b g h e w (i + j) A y = fibreEquiv b g h e w i A z ≫
        (smallEtalePullbackAb b).map φ := by
  obtain ⟨φ, hφ⟩ := exists_constantAction g i A x
  refine ⟨φ, ?_⟩
  intro Ω _ _ T b h e w _ _ z y d v hc hd
  subst d
  refine section_eq_of_comp ((constantBaseChange b g h e w (i + j)).app A)
    ((smallEtalePullbackAb b).map φ) (edgeMap h (i + j) ((liftedConstant T).obj A))
    (fibreEquiv_comp b g h e w (i + j) A y) hc ?_
  exact hφ b h e w _ _ (fibreEquiv_comp b g h e w i A z).symm

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [IsProper g] (ℓ : ℕ) [Fact ℓ.Prime] (i r : ℕ)

/-- Cup product with the restriction of a class on the total space
comes from a morphism on the base, even in positive degree. -/
theorem exists_fibre_cup_map {j : ℕ} (x : finiteLevelCohomology X ℓ r j) :
    let A := (liftedConstant X).obj (ellPowerCoefficients ℓ r)
    ∃ φ : ((smallEtalePushforwardAb g).rightDerived i).obj A ⟶
        ((smallEtalePushforwardAb g).rightDerived (i + j)).obj A,
      ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] {T : Scheme.{u}}
        (b : Spec (.of Ω) ⟶ Y) (h : T ⟶ Spec (.of Ω)) (e : T ⟶ X)
        (sq : IsPullback e h g b) (z : finiteLevelCohomology T ℓ r i),
      levelFibreEquiv b g h e sq ℓ (i + j) r
          (finiteLevelCup T ℓ r i j (i + j) rfl z (finiteLevelCohomologyPullback ℓ e r j x)) =
        levelFibreEquiv b g h e sq ℓ i r z ≫ (smallEtalePullbackAb b).map φ := by
  obtain ⟨φ, hφ⟩ := exists_fibreAction g i (ellPowerCoefficients ℓ r)
    (liftedRightAction ℓ r X j x)
  refine ⟨φ, ?_⟩
  intro Ω _ _ T b h e sq z
  have h₁ := level_baseChange b g h e sq ℓ i r
  have h₂ := level_baseChange b g h e sq ℓ (i + j) r
  exact hφ b h e sq.w.symm z
    (finiteLevelCup T ℓ r i j (i + j) rfl z (finiteLevelCohomologyPullback ℓ e r j x))
    (liftedRightAction ℓ r T j (finiteLevelCohomologyPullback ℓ e r j x))
    (liftedRightAction_cup ℓ r z (finiteLevelCohomologyPullback ℓ e r j x))
    (liftedRightAction_pullback ℓ r e j x)

end EtaleCohomology.Families

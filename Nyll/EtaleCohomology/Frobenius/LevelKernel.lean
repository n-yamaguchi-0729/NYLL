/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupportFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.Transition

/-!
# Torsion in the kernel of the transition on compactly supported cohomology

The Verschiebung on a coefficient system realizes multiplication by the
prime through the preceding level. Its image under the cohomology functor
bounds every kernel, without a smoothness or flatness assumption.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Stacks.EtaleCohomology

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfSize

private theorem map_factor {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (R : C ⥤ D) [R.Additive]
    {A B : C} (f : A ⟶ B) (g : B ⟶ A) (d : ℕ) (h : f ≫ g = d • 𝟙 A)
    {M : D} (a : R.obj B ⟶ M) (b : M ⟶ R.obj B) (he : a ≫ b = 𝟙 _) :
    (R.map f ≫ a) ≫ b ≫ R.map g = d • 𝟙 (R.obj A) := by
  rw [Category.assoc, ← Category.assoc a, he, Category.id_comp, ← R.map_comp,
    h, R.map_nsmul, R.map_id]

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [Fact ℓ.Prime] [IsNoetherian X.obj]

private theorem padicTransition_factor (F : LAdicSheaf B X ℓ) (n : ℕ) :
    ∃ v : LAdicSheaf.padicLevel B X ℓ F n ⟶ LAdicSheaf.padicLevel B X ℓ F (n + 1),
      LAdicSheaf.padicTransition B X ℓ F n ≫ v =
        ℓ • 𝟙 (LAdicSheaf.padicLevel B X ℓ F (n + 1)) := by
  let J := SmallEtale.topology B X.obj X.property
  let R := sheafCompose J
    (ModuleCat.restrictScalars.{u + 1, 0, 0} (PadicInt.toZModPow (p := ℓ) (n + 2)))
  let e := ModuleCat.restrictScalarsComp'.{u + 1} (PadicInt.toZModPow (n + 2))
    (finiteLevelRingHom ℓ n) (PadicInt.toZModPow (n + 1)) (toZModPow_succ_comp ℓ n)
  have hR : R.Additive := by
    constructor
    intro M N u v
    ext U : 3
    rfl
  have he : (sheafCompose_map J e.inv).app (F.level n) ≫
      (sheafCompose_map J e.hom).app (F.level n) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← sheafCompose_comp, e.inv_hom_id, sheafCompose_id]
    rfl
  exact ⟨(sheafCompose_map J e.hom).app (F.level n) ≫ R.map (LAdicSheaf.verschiebung F n),
    map_factor R _ _ ℓ (LAdicSheaf.transition_verschiebung F n) _ _ he⟩

variable {k : Type u} [Field k] (f : X.obj ⟶ Spec (.of k))
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- The kernel of each geometric cohomology transition is killed by ℓ. -/
theorem smul_eq_zero_of_compactSupport_transition_eq_zero (F : LAdicSheaf B X ℓ)
    (i : ℤ) (n : ℕ) (x : (geometricCompactSupportPadicCohomology B X ℓ f j kbar i).obj
      (LAdicSheaf.padicLevel B X ℓ F (n + 1)))
    (hx : (LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j kbar F i).map
      (homOfLE (n.le_add_right 1)).op x = 0) :
    (ℓ : ℤ_[ℓ]) • x = 0 := by
  obtain ⟨v, hv⟩ := padicTransition_factor B X ℓ F n
  let H := geometricCompactSupportPadicCohomology B X ℓ f j kbar i
  have he := congrArg H.map hv
  rw [H.map_comp, H.map_nsmul, H.map_id] at he
  rw [LAdicSheaf.geometricCompactlySupportedCohomologySystem_map_succ] at hx
  rw [Nat.cast_smul_eq_nsmul]
  have he' : H.map v (H.map (LAdicSheaf.padicTransition B X ℓ F n) x) = ℓ • x :=
    ConcreteCategory.congr_hom he x
  exact he'.symm.trans ((congrArg (fun y => H.map v y) hx).trans (map_zero _))

end EtaleCohomology

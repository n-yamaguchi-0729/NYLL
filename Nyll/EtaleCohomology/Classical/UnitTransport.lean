/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantAction
public import Nyll.EtaleCohomology.Classical.ExtCoordinates
public import Nyll.EtaleCohomology.Classical.FiniteYoneda
public import Nyll.EtaleCohomology.Sites.ConstantPullback
public import Nyll.EtaleCohomology.Sites.PullbackStalks
import Nyll.EtaleCohomology.Sites.CoefficientInverseImage

/-!
# Lifting inverse image of self-extensions to the large module site

The comparison of the left adjoints to pushforward is invertible
on the constant module. Composing the endpoint isomorphisms gives a
single coefficient identification valid in every degree.
-/

public section

universe a b c d u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.ExtUnitAction EtaleCohomology.Sites
open Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

-- Compute the forward map before specializing the categories. Its
-- bijectivity proof and the chosen inverse do not enter the square.
private theorem selfExtAddEquiv_apply
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt.{a} C] [HasExt.{b} D] [EnoughInjectives C]
    (P : C ⥤ D) [P.Full] [P.Faithful] [P.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A : C} {B : D} (t : P.obj A ≅ B)
    (hI : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{b} B (P.obj I) (n + 1)))
    (i : ℕ) (x : Ext.{a} A A i) :
    selfExtAddEquiv P t hI i x = sandwich t.inv (x.mapExactFunctor P) t.hom := by
  rw [sandwich, ← Ext.comp_assoc_of_third_deg_zero]
  rfl

private theorem exists_selfExt_square
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
    [HasExt.{a} C] [HasExt.{b} D] [HasExt.{c} C'] [HasExt.{d} D']
    (F : C ⥤ D) (G : C' ⥤ D') (P : C ⥤ C') (Q : D ⥤ D')
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    [EnoughInjectives C] [EnoughInjectives D] [P.Full] [P.Faithful] [Q.Full] [Q.Faithful]
    (τ : P ⋙ G ⟶ F ⋙ Q) {A : C} [IsIso (τ.app A)] {A' : C'} {U : D} {U' : D'}
    (e : F.obj A ≅ U) (t : P.obj A ≅ A') (v : Q.obj U ≅ U')
    (hP : ∀ (I : C) [Injective I] (n : ℕ), Subsingleton (Ext.{c} A' (P.obj I) (n + 1)))
    (hQ : ∀ (I : D) [Injective I] (n : ℕ), Subsingleton (Ext.{d} U' (Q.obj I) (n + 1))) :
    ∃ e' : G.obj A' ≅ U', ∀ i (x : Ext.{a} A A i),
      selfExtAddEquiv Q v hQ i (sandwich e.inv (x.mapExactFunctor F) e.hom) =
        selfExtCoordinates e' i ((selfExtAddEquiv P t hP i x).mapExactFunctor G) := by
  let e' := (G.mapIso t).symm ≪≫ asIso (τ.app A) ≪≫ Q.mapIso e ≪≫ v
  have he : τ.app A ≫ Q.map e.hom ≫ v.hom = G.map t.hom ≫ e'.hom := by
    change _ = G.map t.hom ≫ G.map t.inv ≫ τ.app A ≫ Q.map e.hom ≫ v.hom
    rw [← Category.assoc (G.map t.hom), ← G.map_comp, t.hom_inv_id, G.map_id,
      Category.id_comp]
  refine ⟨e', fun i x => ?_⟩
  rw [selfExtAddEquiv_apply, selfExtAddEquiv_apply]
  exact sandwich_mapExactFunctor_square F G P Q τ e t v e' he x

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (Λ : Type) [CommRing Λ]

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- The comparison from the small coefficient universe to the large one
commutes with pullback in a common choice of coordinates. -/
theorem exists_unitExtLift_pullback :
    let G := etaleModuleInverseImage.{u, 0} Λ f
    let A := constantModuleSheaf Λ X.smallEtaleTopology
    let B := constantModuleSheaf Λ Y.smallEtaleTopology
    let t := (etalePullbackConstantIso f (ULift.{u} Λ)).app
      (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ))
    ∃ e : G.obj A ≅ B, ∀ i (x : Ext.{u} (liftedUnitSheaf X Λ) (liftedUnitSheaf X Λ) i),
      unitExtLift Y Λ i
        (sandwich t.inv (x.mapExactFunctor (etalePullback f (ULift.{u} Λ))) t.hom) =
          selfExtCoordinates e i ((unitExtLift X Λ i x).mapExactFunctor G) := by
  let P := moduleSheafLift X Λ
  let Q := moduleSheafLift Y Λ
  let F := etalePullback f (ULift.{u} Λ)
  let G := etaleModuleInverseImage.{u, 0} Λ f
  let h := etalePullbackPushforwardAdjunction f (ULift.{u} Λ)
  let h' := etaleModuleInverseImageAdj.{u, 0} Λ f
  let τ : P ⋙ G ⟶ F ⋙ Q :=
    coefficientInverseImageComparison (smallEtaleBaseChange f) (moduleUniverseLift.{u} Λ) h h'
  have : IsIso (τ.app (liftedUnitSheaf X Λ)) :=
    isIso_coefficientInverseImageComparison_constant (smallEtaleBaseChange f)
      (moduleUniverseLift.{u} Λ) h h' terminalIsTerminal
      (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ X.Etale))
      (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ))
  exact exists_selfExt_square.{u, u, u + 1, u + 1} F G P Q τ
    ((etalePullbackConstantIso f (ULift.{u} Λ)).app (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ)))
    (moduleSheafLiftUnitIso X Λ) (moduleSheafLiftUnitIso Y Λ)
    (acyclic_lifted_injective X Λ) (acyclic_lifted_injective Y Λ)

/-- In the regular module coordinates, first identify a cohomology class
with a self-extension and then lift its coefficient universe. -/
theorem unitCohomologyYonedaEquiv_apply_regular (Z : Scheme.{u}) (Λ : Type) [CommRing Λ]
    (i : ℕ)
    (x : etaleCohomology Z (ULift.{u} Λ) (regularCoefficient Z (ULift.{u} Λ)) i) :
    unitCohomologyYonedaEquiv Z Λ i x =
      unitExtLift Z Λ i
        ((etaleConstantModuleExtCohomologyEquiv Z (ULift.{u} Λ)
          (regularCoefficient Z (ULift.{u} Λ)) i).symm x) :=
  rfl

end EtaleCohomology.Classical

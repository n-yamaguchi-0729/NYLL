/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.FibreDelta
public import Nyll.EtaleCohomology.Families.SectionValues

/-!
# Equivariance of the fibre comparison in degree zero

Restriction of a section followed by a change of coefficients is
the same map as pullback on Ext in degree zero.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X T : Scheme.{u}} (p : T ⟶ X)

/-- Comparison of the initial Ext functor with ordinary global sections. -/
def fibreDeltaZero :
    (fibreDelta p).functor 0 ≅ smallEtalePullbackAb p ⋙ Sheaf.Γ T.smallEtaleTopology Ab.{u + 1} :=
  Functor.isoWhiskerLeft (smallEtalePullbackAb p)
    (ModuleSheafCohomology.extZeroIsoCoyoneda (sectionSource T) ≪≫ sectionValueIso T)

private theorem fibreDeltaZero_mk₀ (F : Sheaf X.smallEtaleTopology Ab.{u + 1})
    (x : sectionSource T ⟶ (smallEtalePullbackAb p).obj F) :
    (fibreDeltaZero p).hom.app F (Ext.mk₀ x) = (sectionValueIso T).hom.app _ x :=
  congrArg ((sectionValueIso T).hom.app ((smallEtalePullbackAb p).obj F))
    (Ext.addEquiv₀.apply_symm_apply x)

variable (f : T ⟶ T)
    (a : smallEtalePullbackAb p ⋙ smallEtalePullbackAb f ⟶ smallEtalePullbackAb p)

/-- Pullback plus the coefficient map on global sections. -/
def fibreSectionAction :
    smallEtalePullbackAb p ⋙ Sheaf.Γ T.smallEtaleTopology Ab.{u + 1} ⟶
    smallEtalePullbackAb p ⋙ Sheaf.Γ T.smallEtaleTopology Ab.{u + 1} :=
  Functor.whiskerLeft (smallEtalePullbackAb p) (smallEtaleGlobalSectionsRestrictionAb f) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight a (Sheaf.Γ T.smallEtaleTopology Ab.{u + 1})

private theorem sectionValue_comp {C : Type*} [Category.{v} C] [Preadditive C]
    {I F G : C} {P : C ⥤ Ab.{v}}
    (e : preadditiveCoyoneda.obj (Opposite.op I) ≅ P) (x : I ⟶ F) (u : F ⟶ G) :
    e.hom.app G (x ≫ u) = P.map u (e.hom.app F x) :=
  ConcreteCategory.congr_hom (e.hom.naturality u) x

private theorem fibreDeltaAction_zero (F : Sheaf X.smallEtaleTopology Ab.{u + 1})
    (x : Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj F) 0) :
    ((fibreDeltaAction p f a).app 0).app F x = etaleCohomologyPullback f (a.app F) 0 x := rfl

private theorem comp_ext {A B C : Ab.{v}} (t : A ⟶ A) (e : A ⟶ B)
    (u : B ⟶ C) (r : C ⟶ B) (h : ∀ x : A, e (t x) = r (u (e x))) :
    t ≫ e = e ≫ u ≫ r :=
  ConcreteCategory.hom_ext _ _ h

/-- The two descriptions of pullback on degree-zero cohomology agree. -/
theorem fibreDeltaZero_action :
    (fibreDeltaAction p f a).app 0 ≫ (fibreDeltaZero p).hom =
      (fibreDeltaZero p).hom ≫ fibreSectionAction p f a := by
  apply NatTrans.ext
  funext F
  simp only [NatTrans.comp_app, fibreSectionAction, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Category.id_comp]
  apply comp_ext
  intro x
  change Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj F) 0 at x
  obtain ⟨x, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [Ext.addEquiv₀_symm_apply, fibreDeltaAction_zero, etaleCohomologyPullback_mk₀,
    fibreDeltaZero_mk₀, fibreDeltaZero_mk₀, ← Category.assoc]
  exact (sectionValue_comp (sectionValueIso T) (pullSection f x) (a.app F)).trans
    (congrArg ((Sheaf.Γ T.smallEtaleTopology Ab.{u + 1}).map (a.app F)) (sectionValueIso_pull f x))

end EtaleCohomology.Families

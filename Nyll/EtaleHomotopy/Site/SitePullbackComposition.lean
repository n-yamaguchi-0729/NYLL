/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteMapComposition

/-!
# Composition of inverse images on the simplicial étale site

Taking mates of the direct image isomorphisms gives the identity and
composition constraints for inverse image. Applied to a sheaf defined
by a system on the simplex category, these constraints agree with
the comparison obtained by pulling that system back.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

private theorem conjugate_leftAdjointUniq_ofNatIsoRight
    {A B : Type*} [Category* A] [Category* B] {L M : A ⥤ B} {R S : B ⥤ A}
    (a : L ⊣ R) (b : M ⊣ S) (e : R ≅ S) :
    conjugateEquiv b a ((a.ofNatIsoRight e).leftAdjointUniq b).hom = e.inv := by
  apply (conjugateEquiv b a).symm.injective
  rw [Equiv.symm_apply_apply]
  apply NatTrans.ext
  funext x
  apply ((a.ofNatIsoRight e).homEquiv x _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.homEquiv_unit, ← unit_conjugateEquiv_symm, Category.assoc,
    Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

variable {J : Type} [SmallCategory J] {X Y Z : J ⥤ Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  (C : Type*) [Category* C] [HasColimitsOfSize.{u, u + 1} C]
  [HasWeakSheafify (etaleTopology X) C] [HasWeakSheafify (etaleTopology Y) C]
  [HasWeakSheafify (etaleTopology Z) C]

/-- Inverse image along an identity is canonically the identity. -/
def sitePullbackId (X : J ⥤ Scheme.{u}) [HasWeakSheafify (etaleTopology X) C] :
    sitePullback (𝟙 X) C ≅ 𝟭 _ :=
  (conjugateIsoEquiv Adjunction.id (siteAdjunction (𝟙 X) C)).symm (sitePushforwardId C X).symm

/-- Inverse image along a composite is canonically the composite of inverse images. -/
def sitePullbackComp : sitePullback (g ≫ f) C ≅ sitePullback f C ⋙ sitePullback g C :=
  (conjugateIsoEquiv ((siteAdjunction f C).comp (siteAdjunction g C))
    (siteAdjunction (g ≫ f) C)).symm (sitePushforwardComp f g C)

/-- The sheaf comparison is the mate of evaluation on whole levels. -/
theorem conjugate_sheafOfSystemPullback :
    conjugateEquiv ((systemAdjunction X C).comp (siteAdjunction f C)) (systemAdjunction Y C)
      (sheafOfSystemPullback f C).hom = (levelSystemPushforward f C).inv :=
  conjugate_leftAdjointUniq_ofNatIsoRight _ _ _

/-- The identity constraint respects sheaves arising from systems of coefficients. -/
theorem sheafOfSystemPullback_id (X : J ⥤ Scheme.{u})
    [HasWeakSheafify (etaleTopology X) C] :
    (sheafOfSystemPullback (𝟙 X) C).hom ≫
        Functor.whiskerLeft (sheafOfSystem X C) (sitePullbackId C X).hom ≫
          (sheafOfSystem X C).rightUnitor.hom = 𝟙 _ := by
  let a := systemAdjunction X C
  let b := siteAdjunction (𝟙 X) C
  apply (conjugateEquiv a a).injective
  rw [conjugateEquiv_id, ← conjugateEquiv_comp a (a.comp b) a,
    ← conjugateEquiv_comp a (a.comp Adjunction.id) (a.comp b),
    conjugateEquiv_rightUnitor_hom, conjugateEquiv_whiskerLeft]
  have he : conjugateEquiv Adjunction.id b (sitePullbackId C X).hom =
      (sitePushforwardId C X).inv :=
    (conjugateEquiv Adjunction.id b).apply_symm_apply _
  rw [he, conjugate_sheafOfSystemPullback, levelSystemPushforward_id]
  exact Iso.hom_inv_id ((levelSystem X C).leftUnitor.symm ≪≫
    Functor.isoWhiskerRight (sitePushforwardId C X).symm (levelSystem X C))

/-- The composition constraint respects sheaves arising from systems of coefficients. -/
theorem sheafOfSystemPullback_comp :
    (sheafOfSystemPullback (g ≫ f) C).hom ≫
        Functor.whiskerLeft (sheafOfSystem X C) (sitePullbackComp f g C).hom =
      (sheafOfSystemPullback g C).hom ≫
        Functor.whiskerRight (sheafOfSystemPullback f C).hom (sitePullback g C) ≫
          (Functor.associator _ _ _).hom := by
  let a := systemAdjunction X C
  let b := systemAdjunction Y C
  let c := systemAdjunction Z C
  let d := siteAdjunction f C
  let e := siteAdjunction g C
  let m := siteAdjunction (g ≫ f) C
  apply (conjugateEquiv (a.comp (d.comp e)) c).injective
  rw [← conjugateEquiv_comp _ (a.comp m) c,
    ← conjugateEquiv_comp _ (b.comp e) c,
    ← conjugateEquiv_comp _ ((a.comp d).comp e) (b.comp e),
    conjugateEquiv_associator_hom, conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight]
  have he : conjugateEquiv (d.comp e) m (sitePullbackComp f g C).hom =
      (sitePushforwardComp f g C).hom :=
    (conjugateEquiv (d.comp e) m).apply_symm_apply _
  rw [he, conjugate_sheafOfSystemPullback, conjugate_sheafOfSystemPullback,
    conjugate_sheafOfSystemPullback]
  exact congrArg Iso.inv (levelSystemPushforward_comp f g C)

/-- Identity on one coefficient system. -/
@[reassoc]
theorem sheafOfSystemPullback_id_app (X : J ⥤ Scheme.{u})
    [HasWeakSheafify (etaleTopology X) C] (S : Jᵒᵖ ⥤ C) :
    (sheafOfSystemPullback (𝟙 X) C).hom.app S ≫
      (sitePullbackId C X).hom.app ((sheafOfSystem X C).obj S) = 𝟙 _ := by
  have h := NatTrans.congr_app (sheafOfSystemPullback_id C X) S
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    NatTrans.id_app] at h
  erw [Category.comp_id] at h
  exact h

/-- Composition on one coefficient system. -/
@[reassoc]
theorem sheafOfSystemPullback_comp_app (S : Jᵒᵖ ⥤ C) :
    (sheafOfSystemPullback (g ≫ f) C).hom.app S ≫
        (sitePullbackComp f g C).hom.app ((sheafOfSystem X C).obj S) =
      (sheafOfSystemPullback g C).hom.app S ≫
        (sitePullback g C).map ((sheafOfSystemPullback f C).hom.app S) := by
  have h := NatTrans.congr_app (sheafOfSystemPullback_comp f g C) S
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at h
  exact h

end EtaleHomotopy

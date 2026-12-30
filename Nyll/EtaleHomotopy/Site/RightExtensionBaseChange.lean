/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteMapSquare
public import Nyll.EtaleHomotopy.Site.SiteAdjunction
public import Nyll.EtaleHomotopy.Site.RestrictionAdjunctions
public import Mathlib.CategoryTheory.GuitartExact.KanExtension

/-!
# Right extension from a level commutes with direct image

On presheaves the mate is the base change map for right Kan extension.
Guitart exactness of the base change square makes that map invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J] {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X)
  (n : J)
  (C : Type*) [Category* C] [HasLimitsOfSize.{u, u + 1} C]

/-- The mate of compatibility of direct image with restriction to one level. -/
abbrev rightExtensionPushforwardHom :
    rightExtension Y n C ⋙ sitePushforward f C ⟶
      ordinaryPushforward C (f.app n) ⋙ rightExtension X n C :=
  mateEquiv (restrictionRightAdjunction Y n C) (restrictionRightAdjunction X n C)
    (sitePushforwardLevel f C n).hom

/-- The underlying presheaf comparison is the Kan extension base change map. -/
theorem rightExtensionPushforwardHom_app
    (I : Sheaf (Y.obj n).smallEtaleTopology C) :
    ((rightExtensionPushforwardHom f n C).app I).hom =
      ((siteMapSquare f n).op.ranBaseChange (D := C)).app I.obj := by
  let a := restrictionRightAdjunction X n C
  let b := restrictionRightAdjunction Y n C
  have he : (rightExtensionPushforwardHom f n C).app I =
      a.homEquiv _ _ ((sitePushforwardLevel f C n).hom.app ((rightExtension Y n C).obj I) ≫
        (ordinaryPushforward C (f.app n)).map (b.counit.app I)) := by
    rw [← Equiv.symm_apply_eq, Adjunction.homEquiv_counit]
    exact mateEquiv_counit b a (sitePushforwardLevel f C n).hom I
  rw [he]
  unfold a b restrictionRightAdjunction
  erw [Functor.sheafAdjunctionCocontinuous_homEquiv_apply_hom, TwoSquare.ranBaseChange_app]
  apply congrArg
  apply NatTrans.ext
  funext U
  let E := (levelInclusion Y n).op.ran.obj I.obj
  change ((𝟙 _ ≫ E.map ((siteMapLevel f n).inv.app U.unop).op) ≫ 𝟙 _) ≫
    (((levelInclusion Y n).sheafAdjunctionCocontinuous C _ _).counit.app I).hom.app
      ((pullbackEtale (f.app n)).op.obj U) =
    𝟙 _ ≫ E.map ((siteMapLevel f n).inv.app U.unop).op ≫ 𝟙 _ ≫
      ((levelInclusion Y n).op.ranCounit.app I.obj).app ((pullbackEtale (f.app n)).op.obj U)
  erw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.id_comp]

instance : IsIso (rightExtensionPushforwardHom f n C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro I
  have : IsIso ((sheafToPresheaf (etaleTopology X) C).map
      ((rightExtensionPushforwardHom f n C).app I)) := by
    change IsIso ((rightExtensionPushforwardHom f n C).app I).hom
    rw [rightExtensionPushforwardHom_app]
    exact TwoSquare.isIso_ranBaseChange_app (siteMapSquare f n).op I.obj
  exact isIso_of_reflects_iso _ (sheafToPresheaf (etaleTopology X) C)

end EtaleHomotopy

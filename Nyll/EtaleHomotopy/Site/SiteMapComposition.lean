/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Change of base on the simplicial étale site and composition

Pullback of étale opens along an identity or a composite gives canonical
isomorphisms. The induced isomorphisms of direct images are compatible
with evaluation on the whole levels.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {J : Type} [SmallCategory J] {X Y Z : J ⥤ Scheme.{u}}

/-- The projection from pullback along the identity. -/
def siteMapIdHom (X : J ⥤ Scheme.{u}) : siteMap (𝟙 X) ⟶ 𝟭 _ where
  app U := ⟨𝟙 _, SiteMap.fst (𝟙 X) U, by
    change SiteMap.fst (𝟙 X) U ≫ U.hom =
      (SiteMap.obj (𝟙 X) U).hom ≫ X.map (𝟙 U.level)
    rw [SiteMap.fst_hom, X.map_id]
    rfl⟩
  naturality {_ _} a :=
    hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) (SiteMap.map_fst _ a)

instance (U : EtaleOpen X) : IsIso ((siteMapIdHom X).app U) := by
  have : IsIso ((siteMapIdHom X).app U).base := inferInstanceAs (IsIso (𝟙 U.level))
  have : IsIso ((siteMapIdHom X).app U).left :=
    inferInstanceAs (IsIso (pullback.fst U.hom (𝟙 _)))
  exact isIso_of_isIso _

/-- Pullback of simplicial étale opens along the identity. -/
def siteMapId (X : J ⥤ Scheme.{u}) : siteMap (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun U => asIso ((siteMapIdHom X).app U))
    (fun a => (siteMapIdHom X).naturality a)

variable (f : Y ⟶ X) (g : Z ⟶ Y)

namespace SiteMap

/-- The scheme map from the iterated pullback to the single pullback. -/
abbrev compLeft (U : EtaleOpen X) :
    (obj g (obj f U)).left ⟶ (obj (g ≫ f) U).left :=
  (pullbackLeftPullbackSndIso U.hom (f.app U.level) (g.app U.level)).hom

@[reassoc]
theorem compLeft_fst (U : EtaleOpen X) :
    compLeft f g U ≫ fst (g ≫ f) U = fst g (obj f U) ≫ fst f U :=
  pullbackLeftPullbackSndIso_hom_fst _ _ _

@[reassoc]
theorem compLeft_snd (U : EtaleOpen X) :
    compLeft f g U ≫ (obj (g ≫ f) U).hom = (obj g (obj f U)).hom :=
  pullbackLeftPullbackSndIso_hom_snd _ _ _

end SiteMap

/-- The map from iterated base change to base change along the composite. -/
def siteMapCompHom : siteMap f ⋙ siteMap g ⟶ siteMap (g ≫ f) where
  app U := ⟨𝟙 _, SiteMap.compLeft f g U, by
    change SiteMap.compLeft f g U ≫ (SiteMap.obj (g ≫ f) U).hom =
      (SiteMap.obj g (SiteMap.obj f U)).hom ≫ Z.map (𝟙 U.level)
    rw [SiteMap.compLeft_snd, Z.map_id, Category.comp_id]⟩
  naturality {U V} a := by
    refine hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change (SiteMap.map g (SiteMap.map f a)).left ≫ SiteMap.compLeft f g V =
      SiteMap.compLeft f g U ≫ (SiteMap.map (g ≫ f) a).left
    apply SiteMap.hom_ext (g ≫ f)
    · rw [Category.assoc, Category.assoc, SiteMap.compLeft_fst, SiteMap.map_fst,
        SiteMap.map_fst_assoc, SiteMap.map_fst, SiteMap.compLeft_fst_assoc]
    · rw [Category.assoc, Category.assoc, SiteMap.compLeft_snd, SiteMap.map_snd,
        SiteMap.map_snd, SiteMap.compLeft_snd_assoc]
      rfl

instance (U : EtaleOpen X) : IsIso ((siteMapCompHom f g).app U) := by
  have : IsIso ((siteMapCompHom f g).app U).base := inferInstanceAs (IsIso (𝟙 U.level))
  have : IsIso ((siteMapCompHom f g).app U).left :=
    inferInstanceAs (IsIso (pullbackLeftPullbackSndIso U.hom (f.app U.level) (g.app U.level)).hom)
  exact isIso_of_isIso _

/-- Base change of simplicial étale opens along a composite. -/
def siteMapComp : siteMap f ⋙ siteMap g ≅ siteMap (g ≫ f) :=
  NatIso.ofComponents (fun U => asIso ((siteMapCompHom f g).app U))
    (fun a => (siteMapCompHom f g).naturality a)

variable (C : Type*) [Category* C]

/-- Direct image along the identity. -/
def sitePushforwardId (X : J ⥤ Scheme.{u}) : sitePushforward (𝟙 X) C ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (siteMapId X) C _

/-- Direct image along a composite. -/
def sitePushforwardComp : sitePushforward g C ⋙ sitePushforward f C ≅ sitePushforward (g ≫ f) C :=
  Functor.sheafPushforwardContinuousComp' (siteMapComp f g) C _ (etaleTopology Y) _

/-- Evaluation on whole levels respects the direct image identity isomorphism. -/
theorem levelSystemPushforward_id (X : J ⥤ Scheme.{u}) :
    levelSystemPushforward (𝟙 X) C =
      (levelSystem X C).leftUnitor.symm ≪≫
        Functor.isoWhiskerRight (sitePushforwardId C X).symm (levelSystem X C) := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  apply NatTrans.ext
  funext n
  change F.obj.map ((siteMapWhole (𝟙 X)).hom.app n.unop).op =
    𝟙 _ ≫ 𝟙 _ ≫ F.obj.map ((siteMapId X).hom.app ((whole X).obj n.unop)).op
  erw [Category.id_comp, Category.id_comp]
  apply congrArg F.obj.map
  apply congrArg Quiver.Hom.op
  exact whole_ext rfl

/-- Evaluation on whole levels respects the direct image composition isomorphism. -/
theorem levelSystemPushforward_comp :
    levelSystemPushforward (g ≫ f) C ≪≫
        Functor.isoWhiskerRight (sitePushforwardComp f g C).symm (levelSystem X C) =
      levelSystemPushforward g C ≪≫
        Functor.isoWhiskerLeft (sitePushforward g C) (levelSystemPushforward f C) ≪≫
          (Functor.associator _ _ _).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  apply NatTrans.ext
  funext n
  change F.obj.map ((siteMapWhole (g ≫ f)).hom.app n.unop).op ≫
      F.obj.map ((siteMapComp f g).hom.app ((whole X).obj n.unop)).op ≫ 𝟙 _ =
    F.obj.map ((siteMapWhole g).hom.app n.unop).op ≫
      F.obj.map ((siteMap g).map ((siteMapWhole f).hom.app n.unop)).op ≫ 𝟙 _
  erw [Category.comp_id, Category.comp_id, ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp]
  apply congrArg F.obj.map
  apply congrArg Quiver.Hom.op
  exact whole_ext rfl

end EtaleHomotopy

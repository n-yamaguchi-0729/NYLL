/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Nyll.EtaleHomotopy.Site.ReindexBaseChange
public import Nyll.EtaleHomotopy.Site.ReindexSections

/-!
# Sections and base change of systems of coefficients

The adjunction for systems specializes on the constant system to
evaluation of sections on the whole levels. The comparison on direct
images can be computed at any index, before or after restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X)

theorem systemAdjunction_constant (R : Ab.{u + 1}) (F : AbelianSheaf X)
    (g : (constantSheaf (etaleTopology X) _).obj R ⟶ F) :
    (systemAdjunction X _).homEquiv ((Functor.const _).obj R) F g =
      sectionReindexEquiv (whole X).op F.obj R
        ((sheafificationAdjunction (etaleTopology X) _).homEquiv _ F g) := by
  unfold systemAdjunction
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext i
  exact Category.id_comp _

/-- The adjoint of the canonical comparison is induced by the unit of inverse image. -/
theorem sheafOfSystemPullback_homEquiv (D : Jᵒᵖ ⥤ Ab.{u + 1}) {F : AbelianSheaf Y}
    (h : (inverseImage f).obj ((sheafOfSystem X _).obj D) ⟶ F) :
    (systemAdjunction Y _).homEquiv D F
      ((sheafOfSystemPullback f _).hom.app D ≫ h) ≫ (levelSystemPushforward f _).hom.app F =
        (systemAdjunction X _).homEquiv D _ ((siteAdjunction f _).homEquiv _ _ h) := by
  unfold sheafOfSystemPullback
  rw [← Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Adjunction.comp_homEquiv, Equiv.trans_apply]

theorem sheafOfSystemPullback_unit (D : Jᵒᵖ ⥤ Ab.{u + 1}) :
    (systemAdjunction Y _).homEquiv D _ ((sheafOfSystemPullback f _).hom.app D) ≫
        (levelSystemPushforward f _).hom.app ((inverseImage f).obj ((sheafOfSystem X _).obj D)) =
      (systemAdjunction X _).homEquiv D _
        ((siteAdjunction f _).unit.app ((sheafOfSystem X _).obj D)) := by
  have h := sheafOfSystemPullback_homEquiv f D (𝟙 _)
  erw [Category.comp_id, Adjunction.homEquiv_unit (siteAdjunction f _),
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

theorem levelSystemPushforward_reindex (a : K ⥤ J) (F : AbelianSheaf Y) (k : Kᵒᵖ) :
    ((levelSystemPushforward (Functor.whiskerLeft a f) _).hom.app
      ((reindexSheaf Y a _).obj F)).app k =
        ((levelSystemPushforward f _).hom.app F).app (a.op.obj k) := by
  change F.obj.map ((reindexOpen Y a).map
    ((siteMapWhole (Functor.whiskerLeft a f)).hom.app k.unop)).op =
      F.obj.map ((siteMapWhole f).hom.app (a.obj k.unop)).op
  apply congrArg F.obj.map
  apply congrArg Quiver.Hom.op
  apply whole_ext
  exact a.map_id k.unop

end EtaleHomotopy

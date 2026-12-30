/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ReindexBaseChange
public import Nyll.EtaleHomotopy.Site.RestrictionBaseChange

/-!
# Base change for restriction of diagrams is invertible

The mate for reindexing restricts to the comparison with ordinary
inverse image at every level. Since these comparisons are isomorphisms,
so is the mate, even when the indexing functor is not fully faithful.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X) (a : K ⥤ J)

private theorem level_app (k : K) (F : AbelianSheaf X) (U : (X.obj (a.obj k)).Etale) :
    ((reindexSheafLevel X a Ab.{u + 1} k).hom.app F).hom.app (op U) =
      𝟙 (F.obj.obj (op ((levelInclusion X (a.obj k)).obj U))) := by
  change 𝟙 _ ≫ F.obj.map (𝟙 _) = _
  erw [F.obj.map_id, Category.id_comp]
  rfl

private theorem push_app (j : J) (F : AbelianSheaf Y) (U : (X.obj j).Etale) :
    ((sitePushforwardLevel f Ab.{u + 1} j).hom.app F).hom.app (op U) =
      𝟙 (((sitePushforward f _).obj F).obj.obj (op ((levelInclusion X j).obj U))) := by
  change (𝟙 _ ≫ F.obj.map (𝟙 _)) ≫ 𝟙 _ = _
  erw [F.obj.map_id, Category.id_comp]
  rfl

private theorem push_level (k : K) (F : AbelianSheaf Y) :
    (sitePushforwardLevel (Functor.whiskerLeft a f) _ k).hom.app
        ((reindexSheaf Y a _).obj F) ≫
      (ordinaryPushforward _ (f.app (a.obj k))).map ((reindexSheafLevel Y a _ k).hom.app F) =
    (reindexSheafLevel X a _ k).hom.app ((sitePushforward f _).obj F) ≫
      (sitePushforwardLevel f _ (a.obj k)).hom.app F := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change _ ≫ ((reindexSheafLevel Y a _ k).hom.app F).hom.app
    (op ((pullbackEtale (f.app (a.obj k))).obj U.unop)) = _ ≫ _
  erw [push_app, level_app, level_app]
  rfl

private theorem level_square {D U V A B : Type*} [Category* D] [Category* U] [Category* V]
    [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A} {M : U ⥤ V} {N : V ⥤ U}
    (d : L ⊣ R) (b : M ⊣ N) {i : D ⥤ U} {u : D ⥤ A} {s : U ⥤ A} {t : V ⥤ B}
    (α : i ⋙ s ⟶ u) (β : N ⋙ s ⟶ t ⋙ R)
    {F H : D} {P : V} {Z : B} (g : F ⟶ H) (δ : t.obj P ⟶ Z)
    (γ : u.obj H ⟶ R.obj Z) (w : i.obj H ⟶ N.obj P)
    (e : M.obj (i.obj F) ⟶ P) (r : L.obj (s.obj (i.obj F)) ⟶ t.obj (M.obj (i.obj F)))
    (q : L.obj (u.obj F) ⟶ Z)
    (he : b.homEquiv _ _ e = i.map g ≫ w)
    (hr : d.homEquiv _ _ r = s.map (b.unit.app (i.obj F)) ≫ β.app _)
    (hq : d.homEquiv _ _ q = u.map g ≫ γ)
    (h : s.map w ≫ β.app P ≫ R.map δ = α.app H ≫ γ) :
    r ≫ t.map e ≫ δ = L.map (α.app F) ≫ q := by
  apply (d.homEquiv _ _).injective
  have hn : s.map (N.map e) ≫ β.app P = β.app _ ≫ R.map (t.map e) := β.naturality e
  rw [b.homEquiv_unit] at he
  rw [← Category.assoc, d.homEquiv_naturality_right, d.homEquiv_naturality_right, hr,
    d.homEquiv_naturality_left, hq,
    Category.assoc (s.map _) (β.app _), ← hn, ← Category.assoc _ (s.map (N.map e)),
    ← s.map_comp, he, s.map_comp, Category.assoc, Category.assoc,
    h, ← Category.assoc]
  exact (congrArg (· ≫ γ) (α.naturality g)).trans (Category.assoc _ _ _)

/-- The comparison on a level, expressed in terms of ordinary inverse images. -/
theorem reindexPullbackHom_level (F : AbelianSheaf X) (k : K) :
    (inverseImageRestriction (Functor.whiskerLeft a f) k).hom.app
        ((reindexSheaf X a _).obj F) ≫
      (restrictSheaf (a ⋙ Y) k _).map ((reindexPullbackHom f a).app F) ≫
      (reindexSheafLevel Y a _ k).hom.app ((inverseImage f).obj F) =
    (ordinaryPullback (f.app (a.obj k))).map ((reindexSheafLevel X a _ k).hom.app F) ≫
      (inverseImageRestriction f (a.obj k)).hom.app F := by
  let t := Functor.whiskerLeft a f
  let e := (reindexPullbackHom f a).app F
  let η := (siteAdjunction f Ab.{u + 1}).unit.app F
  let P := (inverseImage f).obj F
  refine level_square (ordinaryAdjunction (f.app (a.obj k))) (siteAdjunction t _)
    (reindexSheafLevel X a Ab.{u + 1} k).hom (sitePushforwardLevel t _ k).hom
    η ((reindexSheafLevel Y a _ k).hom.app P)
    ((sitePushforwardLevel f _ (a.obj k)).hom.app P) (𝟙 _) e
    ((inverseImageRestriction t k).hom.app ((reindexSheaf X a _).obj F))
    ((inverseImageRestriction f (a.obj k)).hom.app F)
    ?_ (inverseImageRestriction_homEquiv t k _) (inverseImageRestriction_homEquiv f _ F) ?_
  · exact (reindexPullbackHom_homEquiv f a F).trans (Category.comp_id _).symm
  · erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact push_level f a k P

theorem isIso_reindexPullbackHom_level (F : AbelianSheaf X) (k : K) :
    IsIso ((restrictSheaf (a ⋙ Y) k _).map ((reindexPullbackHom f a).app F)) := by
  have h := reindexPullbackHom_level f a F k
  rw [← isIso_comp_right_iff _ ((reindexSheafLevel Y a _ k).hom.app ((inverseImage f).obj F)),
    ← isIso_comp_left_iff ((inverseImageRestriction (Functor.whiskerLeft a f) k).hom.app
      ((reindexSheaf X a _).obj F)), h]
  infer_instance

instance : IsIso (reindexPullbackHom f a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf (etaleTopology (a ⋙ Y)) _)]
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  have := isIso_reindexPullbackHom_level f a F U.unop.level
  let j := restrictSheaf (a ⋙ Y) U.unop.level Ab.{u + 1}
  let T := (a ⋙ Y).obj U.unop.level
  let G := sheafToPresheaf T.smallEtaleTopology Ab.{u + 1}
  exact inferInstanceAs (IsIso ((G.map (j.map ((reindexPullbackHom f a).app F))).app
    (op U.unop.obj)))

/-- Inverse image commutes with restriction along any change of indexing category. -/
def reindexPullback :
    reindexSheaf X a Ab.{u + 1} ⋙ inverseImage (Functor.whiskerLeft a f) ≅
      inverseImage f ⋙ reindexSheaf Y a Ab.{u + 1} :=
  asIso (reindexPullbackHom f a)

end EtaleHomotopy

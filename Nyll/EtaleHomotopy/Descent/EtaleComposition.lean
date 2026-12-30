/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteMap

/-!
# Composition along a levelwise étale map

For a levelwise étale map of simplicial schemes, composition on étale opens
is left adjoint to base change. The adjunction uses the full simplicial
site, including morphisms which change the level.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits

noncomputable section

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) [∀ n, Etale (f.app n)]

/-- Regard an étale open over `Y` as an étale open over `X` by composition. -/
def siteCompose : EtaleOpen Y ⥤ EtaleOpen X where
  obj U := ⟨U.level, Scheme.Etale.mk (U.hom ≫ f.app U.level)⟩
  map {U V} g := ⟨g.base, g.left, by
    change g.left ≫ V.hom ≫ f.app V.level = (U.hom ≫ f.app U.level) ≫ X.map g.base
    rw [g.w_assoc, f.naturality, Category.assoc]⟩
  map_id _ := EtaleOpen.hom_ext rfl rfl
  map_comp _ _ := EtaleOpen.hom_ext rfl rfl

/-- The graph of an étale open over `Y` in its base change from `X`. -/
def siteComposeGraph (U : EtaleOpen Y) : U.left ⟶ (SiteMap.obj f ((siteCompose f).obj U)).left :=
  pullback.lift (f := ((siteCompose f).obj U).hom) (g := f.app U.level)
    (𝟙 U.left) U.hom (Category.id_comp _)

@[reassoc]
theorem siteComposeGraph_fst (U : EtaleOpen Y) :
    siteComposeGraph f U ≫ SiteMap.fst f ((siteCompose f).obj U) = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem siteComposeGraph_snd (U : EtaleOpen Y) :
    siteComposeGraph f U ≫ (SiteMap.obj f ((siteCompose f).obj U)).hom = U.hom :=
  pullback.lift_snd _ _ _

/-- The graph gives the unit on étale opens. -/
def siteComposeUnit : 𝟭 (EtaleOpen Y) ⟶ siteCompose f ⋙ siteMap f where
  app U := ⟨𝟙 _, siteComposeGraph f U, by
    change siteComposeGraph f U ≫ (SiteMap.obj f ((siteCompose f).obj U)).hom =
      U.hom ≫ Y.map (𝟙 U.level)
    rw [Y.map_id, Category.comp_id]
    exact siteComposeGraph_snd f U⟩
  naturality {U V} g := by
    refine EtaleOpen.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    apply SiteMap.hom_ext f (U := (siteCompose f).obj V)
    · change (g.left ≫ siteComposeGraph f V) ≫ _ =
        (siteComposeGraph f U ≫ (SiteMap.map f ((siteCompose f).map g)).left) ≫ _
      rw [Category.assoc, Category.assoc, SiteMap.map_fst, siteComposeGraph_fst,
        siteComposeGraph_fst_assoc]
      exact (Category.comp_id g.left).trans (Category.id_comp g.left).symm
    · change (g.left ≫ siteComposeGraph f V) ≫ _ =
        (siteComposeGraph f U ≫ (SiteMap.map f ((siteCompose f).map g)).left) ≫ _
      rw [Category.assoc, Category.assoc, SiteMap.map_snd, siteComposeGraph_snd,
        siteComposeGraph_snd_assoc]
      exact g.w

/-- The first projection from the base change, viewed as a map over `X`. -/
def siteComposeCounit : siteMap f ⋙ siteCompose f ⟶ 𝟭 (EtaleOpen X) where
  app U := ⟨𝟙 _, SiteMap.fst f U, by
    change SiteMap.fst f U ≫ U.hom = ((SiteMap.obj f U).hom ≫ f.app U.level) ≫ X.map (𝟙 _)
    rw [SiteMap.fst_hom, X.map_id, Category.comp_id]⟩
  naturality {_ _} g :=
    EtaleOpen.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm) (SiteMap.map_fst f g)

/-- The composition and base change adjunction on simplicial étale opens. -/
def siteComposeAdjunction : siteCompose f ⊣ siteMap f where
  unit := siteComposeUnit f
  counit := siteComposeCounit f
  left_triangle_components U :=
    EtaleOpen.hom_ext (Category.id_comp _) (siteComposeGraph_fst f U)
  right_triangle_components U := by
    refine EtaleOpen.hom_ext (Category.id_comp _) ?_
    let e : (siteCompose f).obj (SiteMap.obj f U) ⟶ U := (siteComposeCounit f).app U
    apply SiteMap.hom_ext f (U := U)
    · change (siteComposeGraph f (SiteMap.obj f U) ≫ (SiteMap.map f e).left) ≫ _ =
        𝟙 _ ≫ _
      rw [Category.assoc, SiteMap.map_fst, Category.id_comp]
      rw [siteComposeGraph_fst_assoc]
      exact Category.id_comp (SiteMap.fst f U)
    · change (siteComposeGraph f (SiteMap.obj f U) ≫ (SiteMap.map f e).left) ≫ _ =
        𝟙 _ ≫ _
      rw [Category.assoc, SiteMap.map_snd, Category.id_comp]
      rw [siteComposeGraph_snd_assoc]
      change (SiteMap.obj f U).hom ≫ Y.map (𝟙 U.level) = (SiteMap.obj f U).hom
      rw [Y.map_id, Category.comp_id]

end

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.WholeMap
public import Nyll.EtaleHomotopy.Descent.DiagonalSections

/-!
# Identifying the comparison with the unit of inverse image

At each whole level the comparison obtained from the diagonal diagram
is the unit of inverse image followed by the identification of the
base change of a whole level with the corresponding whole level.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (F : AbelianSheaf X)

/-- The unit for a levelwise étale morphism is restriction along the first projection. -/
theorem siteAdjunction_unit_restriction [∀ n, Etale (f.app n)] (V : EtaleOpen X) :
    ((siteAdjunction f _).unit.app F).hom.app (op V) =
      F.obj.map ((siteComposeCounit f).app V).op ≫
        ((inverseImageIsoRestriction f).inv.app F).hom.app (op ((siteMap f).obj V)) := by
  let a := siteAdjunction f Ab.{u + 1}
  let b := (siteComposeAdjunction f).sheafPushforwardContinuous
    (etaleTopology Y) (etaleTopology X) (E := Ab.{u + 1})
  let e := inverseImageIsoRestriction f
  let G := sitePushforward f Ab.{u + 1}
  have h : a.unit.app F = b.unit.app F ≫ G.map (e.inv.app F) := by
    rw [← Adjunction.unit_leftAdjointUniq_hom_app a b, Category.assoc, ← G.map_comp]
    change _ = _ ≫ G.map (e.hom.app F ≫ e.inv.app F)
    rw [e.hom_inv_id_app, G.map_id, Category.comp_id]
  exact congrArg (fun g ↦ g.hom.app (op V)) h

/-- The whole levels of a direct image are those of the original sheaf. -/
def pushforwardWholeIso (G : AbelianSheaf Y) :
    whole X ⋙ ((sitePushforward f _).obj G).obj.rightOp ≅ whole Y ⋙ G.obj.rightOp :=
  Functor.isoWhiskerRight (siteMapWhole f) G.obj.rightOp

private theorem unit_eq [∀ n, Etale (f.app n)] {s : SimplexCategoryᵒᵖ} {B : EtaleOpen X}
    (d : B ⟶ (whole X).obj s) (r : (siteCompose f).obj ((whole Y).obj s) ⟶ B)
    (h : r.base ≫ d.base = 𝟙 s) :
    ((𝟙 _ ≫ F.obj.map d.op) ≫ ((F.obj.map r.op ≫ 𝟙 _) ≫
      ((inverseImageIsoRestriction f).inv.app F).hom.app (op ((whole Y).obj s)))) ≫
      ((inverseImage f).obj F).obj.map ((siteMapWhole f).hom.app s).op =
        ((siteAdjunction f _).unit.app F).hom.app (op ((whole X).obj s)) := by
  let V := (whole X).obj s
  let W := (whole Y).obj s
  let G := ((inverseImage f).obj F).obj
  let e : (siteCompose f).op ⋙ F.obj ⟶ G := ((inverseImageIsoRestriction f).inv.app F).hom
  let p : (siteMap f).obj V ⟶ W := (siteMapWhole f).hom.app s
  have hp : (siteCompose f).map p ≫ r ≫ d = (siteComposeCounit f).app V := by
    apply whole_ext
    change 𝟙 s ≫ r.base ≫ d.base = 𝟙 s
    exact (Category.id_comp _).trans h
  rw [siteAdjunction_unit_restriction]
  change ((𝟙 _ ≫ F.obj.map d.op) ≫ (F.obj.map r.op ≫ 𝟙 _) ≫ e.app (op W)) ≫ G.map p.op =
    F.obj.map ((siteComposeCounit f).app V).op ≫ e.app _
  rw [Category.id_comp, Category.comp_id, Category.assoc, Category.assoc, ← e.naturality p.op]
  change F.obj.map d.op ≫ F.obj.map r.op ≫ F.obj.map ((siteCompose f).map p).op ≫ _ = _
  rw [← hp, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, Category.assoc, Category.assoc]

namespace SimplicialHypercover

variable (U : SimplicialHypercover X)

/-- The augmentation on whole sections is the adjunction unit. -/
theorem augmentationSections_unit :
    (pushforwardWholeIso U.augmentation ((inverseImage U.augmentation).obj F)).hom ≫
      U.augmentationSections F =
        wholeOpMap ((siteAdjunction U.augmentation _).unit.app F) := by
  apply NatTrans.ext
  funext s
  apply Quiver.Hom.unop_inj
  exact unit_eq U.augmentation F ((U.biAugmentation.app s).app s) (U.diagOpensIso.inv.app s)
    (Category.id_comp _)

end SimplicialHypercover

end EtaleHomotopy

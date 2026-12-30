/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ZariskiLifts
public import Nyll.EtaleCohomology.Classical.AbelianPullbackLocalSections

/-!
# Inverse image on Zariski opens inside the small étale site

The lift into the base change of an open immersion is unique over the
source. Consequently the actual inverse-image maps on local sections
commute with restriction, even when the scheme morphism is not dominant.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open Stacks.EtaleCohomology (smallEtaleBaseChange)

namespace EtaleCohomology.Classical

local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  @IsGrothendieckAbelian.hasExt.{u, u + 1, u + 1}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ _
    (Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} X AddCommGrpCat.{u})

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

private def openLift (U : X.Opens) : (opensToEtale Y).obj (f ⁻¹ᵁ U) ⟶
    (smallEtaleBaseChange f).obj ((opensToEtale X).obj U) :=
  etaleBaseChangeLift f (f.resLE U (f ⁻¹ᵁ U) le_rfl) (f.resLE_comp_ι le_rfl)

/-- The actual inverse image of a section over a Zariski open. -/
def pullbackOpenSection (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Opens) :
    openSections F U ⟶ openSections ((etaleAbelianPullback f).obj F) (f ⁻¹ᵁ U) :=
  etaleAbelianPullbackLocalSectionMap f F
    (V := (opensToEtale X).obj U) (W := (opensToEtale Y).obj (f ⁻¹ᵁ U))
    (f.resLE U (f ⁻¹ᵁ U) le_rfl) (f.resLE_comp_ι le_rfl)

/-- Pullback of local sections commutes with every restriction. -/
theorem pullbackOpenSection_restrict (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V U : X.Opens} (h : V ≤ U) (x : openSections F U) :
    restrictOpen ((etaleAbelianPullback f).obj F) (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx)
      (pullbackOpenSection f F U x) = pullbackOpenSection f F V (restrictOpen F h x) := by
  let t := (opensToEtale X).map (homOfLE h)
  let j := (opensToEtale Y).map (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx))
  let tf := (smallEtaleBaseChange f).map t
  have ha : openLift f V ≫ tf = j ≫ openLift f U := by
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono (pullback.snd U.ι f)).mp
    exact (openLift f V ≫ tf).w.trans (j ≫ openLift f U).w.symm
  let H := ((etaleAbelianPullback f).obj F).obj
  let η := (etaleAbelianPullbackPushforwardAdjunction f).unit.app F
  let u : F.obj.obj (op ((opensToEtale X).obj U)) ⟶
      H.obj (op ((smallEtaleBaseChange f).obj ((opensToEtale X).obj U))) :=
    η.hom.app (op ((opensToEtale X).obj U))
  let v : F.obj.obj (op ((opensToEtale X).obj V)) ⟶
      H.obj (op ((smallEtaleBaseChange f).obj ((opensToEtale X).obj V))) :=
    η.hom.app (op ((opensToEtale X).obj V))
  have hunit : F.obj.map t.op ≫ v = u ≫ H.map tf.op := η.hom.naturality t.op
  have hmap : H.map tf.op ≫ H.map (openLift f V).op =
      H.map (openLift f U).op ≫ H.map j.op :=
    (H.map_comp tf.op (openLift f V).op).symm.trans
      ((congrArg (fun k => H.map k.op) ha).trans (H.map_comp (openLift f U).op j.op))
  have he : F.obj.map t.op ≫ (v ≫ H.map (openLift f V).op) =
      (u ≫ H.map (openLift f U).op) ≫ H.map j.op := by
    rw [← Category.assoc, hunit, Category.assoc, hmap, ← Category.assoc]
  exact (ConcreteCategory.congr_hom he x).symm

/-- A coefficient morphism may be applied before or after pulling a local section back. -/
theorem pullbackOpenSection_map {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (U : X.Opens) (x : openSections F U) :
    onOpen ((etaleAbelianPullback f).map φ) (f ⁻¹ᵁ U) (pullbackOpenSection f F U x) =
      pullbackOpenSection f G U (onOpen φ U x) := by
  let V := (opensToEtale X).obj U
  let m := openLift f U
  let η := (etaleAbelianPullbackPushforwardAdjunction f).unit
  let a := (etaleAbelianPullback f).map φ
  let H := ((etaleAbelianPullback f).obj F).obj
  let K := ((etaleAbelianPullback f).obj G).obj
  let u : F.obj.obj (op V) ⟶ H.obj (op ((smallEtaleBaseChange f).obj V)) :=
    (η.app F).hom.app (op V)
  let v : G.obj.obj (op V) ⟶ K.obj (op ((smallEtaleBaseChange f).obj V)) :=
    (η.app G).hom.app (op V)
  have he : φ.hom.app (op V) ≫ v =
      u ≫ a.hom.app (op ((smallEtaleBaseChange f).obj V)) :=
    congrArg (fun k => k.hom.app (op V)) (η.naturality φ)
  have ha : H.map m.op ≫ a.hom.app _ = a.hom.app _ ≫ K.map m.op := a.hom.naturality m.op
  have h : u ≫ H.map m.op ≫ a.hom.app _ =
      φ.hom.app (op V) ≫ v ≫ K.map m.op := by
    rw [ha, ← Category.assoc, ← he, Category.assoc]
  exact ConcreteCategory.congr_hom h x

/-- Evaluation of the pulled-back cohomology class is local inverse image. -/
theorem evaluateOpen_pullback (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.Opens) (x : Sheaf.H.{u} F 0) :
    evaluateOpen ((etaleAbelianPullback f).obj F) (f ⁻¹ᵁ U)
      (etaleAbelianCohomologyPullbackMap f F 0 x) =
      pullbackOpenSection f F U (evaluateOpen F U x) :=
  etaleAbelianCohomologyPullbackMap_zero_local_sections f F
    (V := (opensToEtale X).obj U) (W := (opensToEtale Y).obj (f ⁻¹ᵁ U))
    (f.resLE U (f ⁻¹ᵁ U) le_rfl) (f.resLE_comp_ι le_rfl) x

end EtaleCohomology.Classical

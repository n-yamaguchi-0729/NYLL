/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialAugmentation

/-!
# Diagonal cochains and inverse images

The complex used for refinement is canonically the alternating complex
of whole-level sections of the inverse image on the diagonal simplicial
scheme. Under this identification its augmentation is pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

open EtaleOpen

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X) (F : AbelianSheaf X)

/-- Sections on diagonal opens are whole-level sections of the inverse image. -/
def diagonalOpensInverseImageIso :
    (diagonalOpens X).obj U ⋙ F.obj.rightOp ≅
      whole U.diagonal ⋙ ((inverseImage U.augmentation).obj F).obj.rightOp :=
  Functor.isoWhiskerRight U.diagOpensIso F.obj.rightOp ≪≫
    Functor.isoWhiskerLeft (whole U.diagonal)
      ((Functor.leftOpRightOpEquiv _ _).functor.mapIso
        ((sheafToPresheaf _ _).mapIso ((inverseImageIsoRestriction U.augmentation).app F)).op)

/-- Identification with the alternating cochains of the inverse image. -/
def sectionCochainsIsoWhole :
    (sectionCochains F.obj).obj (op U) ≅ wholeCochains ((inverseImage U.augmentation).obj F).obj :=
  (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).mapIso
    ((alternatingFaceMapComplex _).mapIso (U.diagonalOpensInverseImageIso F).symm).op

theorem sectionCochainsIsoWhole_hom_f (n : ℕ) :
    (U.sectionCochainsIsoWhole F).hom.f n =
      F.obj.map (U.diagOpensIso.inv.app (op ⦋n⦌)).op ≫
        ((inverseImageIsoRestriction U.augmentation).inv.app F).hom.app
          (op ((whole U.diagonal).obj (op ⦋n⦌))) := rfl

/-- The identification intertwines the two augmentations. -/
@[reassoc]
theorem sectionAugmentation_sectionCochainsIsoWhole :
    U.sectionAugmentation F ≫ (U.sectionCochainsIsoWhole F).hom = U.augmentationCochains F := by
  have h : (U.diagonalOpensInverseImageIso F).inv ≫
      Functor.whiskerRight U.diagonalAugmentation F.obj.rightOp = U.augmentationSections F := by
    rw [diagonalAugmentation_sections, augmentationSections, diagonalInverseImageIso,
      Iso.trans_inv, Category.assoc]
    rfl
  let A := alternatingFaceMapComplex Ab.{u + 1}ᵒᵖ
  let B := HomologicalComplex.unopFunctor Ab.{u + 1} (ComplexShape.down ℕ)
  change B.map (A.map (Functor.whiskerRight U.diagonalAugmentation F.obj.rightOp)).op ≫
    B.map (A.map (U.diagonalOpensInverseImageIso F).inv).op = B.map (A.map _).op
  rw [← B.map_comp, ← op_comp, ← A.map_comp, h]

variable {F} {G : AbelianSheaf X}

/-- The identification is natural in the coefficient sheaf. -/
@[reassoc]
theorem sectionCochainsIsoWhole_naturality (g : F ⟶ G) :
    (sectionCochainsMap g.hom).app (op U) ≫ (U.sectionCochainsIsoWhole G).hom =
      (U.sectionCochainsIsoWhole F).hom ≫
        wholeCochainsMap ((inverseImage U.augmentation).map g) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let V := (whole U.diagonal).obj (op ⦋n⦌)
  let e := inverseImageIsoRestriction U.augmentation
  let f := U.diagOpensIso.inv.app (op ⦋n⦌)
  have h := NatTrans.congr_app (congrArg (fun a ↦ a.hom) (e.inv.naturality g)) (op V)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, sectionCochainsIsoWhole_hom_f,
    sectionCochainsIsoWhole_hom_f]
  change g.hom.app _ ≫ G.obj.map f.op ≫ (e.inv.app G).hom.app (op V) =
    (F.obj.map f.op ≫ (e.inv.app F).hom.app (op V)) ≫ _
  erw [← g.hom.naturality_assoc, Category.assoc]
  exact congrArg (F.obj.map f.op ≫ ·) h

end EtaleHomotopy.SimplicialHypercover

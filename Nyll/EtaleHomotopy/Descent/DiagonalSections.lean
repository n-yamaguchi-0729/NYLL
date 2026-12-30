/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.BiSections
public import Nyll.EtaleHomotopy.Descent.EtaleAcyclic
public import Nyll.EtaleHomotopy.Descent.EtaleRestriction

/-!
# Sections over the diagonal hypercover

Identify both ends of the diagonal section comparison with alternating
cochains on whole levels. In particular, inverse image along the
augmentation takes injectives to acyclic sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

open EtaleOpen Bisimplicial

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X) (F : AbelianSheaf X)

/-- Taking sections commutes with restriction to the diagonal. -/
def diagSectionsIso :
    (diag _).obj (U.biSections F) ≅ (diag _).obj U.biOpens ⋙ F.obj.rightOp :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro s t a
    let G := F.obj.rightOp
    change (G.map ((U.biOpens.map a).app s) ≫ G.map ((U.biOpens.obj t).map a)) ≫ 𝟙 _ =
      𝟙 _ ≫ G.map (((U.biOpens.map a).app s) ≫ (U.biOpens.obj t).map a)
    rw [Category.comp_id, Category.id_comp, G.map_comp])

/-- Diagonal sections are sections of the inverse image on the whole levels. -/
def diagonalInverseImageIso :
    (diag _).obj (U.biSections F) ≅
      whole U.diagonal ⋙ ((inverseImage U.augmentation).obj F).obj.rightOp :=
  U.diagSectionsIso F ≪≫ Functor.isoWhiskerRight U.diagOpensIso F.obj.rightOp ≪≫
    Functor.isoWhiskerLeft (whole U.diagonal)
      ((Functor.leftOpRightOpEquiv _ _).functor.mapIso
        ((sheafToPresheaf _ _).mapIso ((inverseImageIsoRestriction U.augmentation).app F)).op)

/-- Restricting the constant resolution direction recovers the base. -/
def diagonalBaseIso :
    (diag _).obj ((whole X ⋙ F.obj.rightOp) ⋙ SimplicialObject.const _) ≅
      whole X ⋙ F.obj.rightOp :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro s t a
    let G := whole X ⋙ F.obj.rightOp
    change (G.map a ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ G.map a
    rw [Category.comp_id, Category.comp_id, Category.id_comp])

/-- The augmentation on level sections, with arrows reversed. -/
def augmentationSections :
    whole U.diagonal ⋙ ((inverseImage U.augmentation).obj F).obj.rightOp ⟶
      whole X ⋙ F.obj.rightOp :=
  (U.diagonalInverseImageIso F).inv ≫ U.diagonalSectionMap F ≫ (diagonalBaseIso F).hom

/-- Pullback on alternating cochains of sections along the augmentation. -/
def augmentationCochains :
    wholeCochains F.obj ⟶ wholeCochains ((inverseImage U.augmentation).obj F).obj :=
  (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map (U.augmentationSections F)).op

/-- Pullback induces an isomorphism on degree zero cohomology of sections. -/
theorem augmentationCochains_zero : QuasiIsoAt (U.augmentationCochains F) 0 := by
  have := U.diagonalSectionMap_zero F
  unfold augmentationCochains
  rw [HomologicalComplex.quasiIsoAt_unopFunctor_map_iff, augmentationSections,
    Functor.map_comp, Functor.map_comp]
  infer_instance

/-- For injective coefficients pullback on sections is a quasi-isomorphism. -/
theorem augmentationCochains_quasiIso [Injective F] : QuasiIso (U.augmentationCochains F) := by
  have := U.diagonalSectionMap_quasiIso F
  unfold augmentationCochains
  rw [HomologicalComplex.quasiIso_unopFunctor_map_iff, augmentationSections,
    Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The inverse image of an injective along the augmentation has no higher cohomology. -/
theorem augmentation_acyclic [Injective F] (n : ℕ) :
    Limits.IsZero ((cohomology U.diagonal (n + 1)).obj ((inverseImage U.augmentation).obj F)) := by
  have h := fun m ↦ injective_restrict_inverseImage U.augmentation m F
  have := U.augmentationCochains_quasiIso F
  apply cohomology_isZero_of_injective_rows _ _ n
  intro i
  exact (quasiIsoAt_iff_exactAt (U.augmentationCochains F) (i + 1)
    (wholeCochains_exactAt_succ F i)).mp inferInstance

end EtaleHomotopy.SimplicialHypercover

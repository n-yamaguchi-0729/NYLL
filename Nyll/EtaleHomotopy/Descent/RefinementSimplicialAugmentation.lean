/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialCochains
public import Nyll.EtaleHomotopy.Descent.RefinementWhole
public import Nyll.EtaleHomotopy.Descent.DiagonalSections

/-!
# The cochain augmentation on the diagonal

For refinements of a simplicial hypercover the augmentations form a
compatible family of maps out of the cochains of the whole base. The
diagonal comparison for bisimplicial sections proves that these maps
are isomorphisms on degree zero, and in all degrees for injectives.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

open EtaleOpen Bisimplicial

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X) (F : AbelianSheaf X)

private theorem whole_hom_ext {V : EtaleOpen X} {s : SimplexCategoryᵒᵖ}
    {f g : V ⟶ (whole X).obj s} (h : f.base = g.base) : f = g :=
  (toWhole_eq f).symm.trans ((congrArg (toWhole V) h).trans (toWhole_eq g))

/-- The diagonal opens map to the whole simplicial scheme. -/
def diagonalAugmentation : (diagonalOpens X).obj U ⟶ whole X where
  app s := (U.biAugmentation.app s).app s
  naturality s t a := by
    apply whole_hom_ext
    change (a ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ a
    rw [Category.comp_id, Category.comp_id, Category.id_comp]

/-- Pull global cochains back to the diagonal section complex. -/
def sectionAugmentation :
    wholeCochains F.obj ⟶ (sectionCochains F.obj).obj (op U) :=
  (HomologicalComplex.unopFunctor _ (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map
      (Functor.whiskerRight U.diagonalAugmentation F.obj.rightOp)).op

theorem diagonalAugmentation_sections :
    Functor.whiskerRight U.diagonalAugmentation F.obj.rightOp =
      (U.diagSectionsIso F).inv ≫ U.diagonalSectionMap F ≫ (diagonalBaseIso F).hom := by
  apply NatTrans.ext
  funext s
  change F.obj.rightOp.map ((U.biAugmentation.app s).app s) =
    𝟙 _ ≫ F.obj.rightOp.map ((U.biAugmentation.app s).app s) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The cochain augmentation always induces an isomorphism in degree zero. -/
theorem sectionAugmentation_zero : QuasiIsoAt (U.sectionAugmentation F) 0 := by
  have := U.diagonalSectionMap_zero F
  unfold sectionAugmentation
  erw [HomologicalComplex.quasiIsoAt_unopFunctor_map_iff, diagonalAugmentation_sections,
    Functor.map_comp, Functor.map_comp]
  exact inferInstanceAs (QuasiIsoAt ((alternatingFaceMapComplex _).map (U.diagSectionsIso F).inv ≫
    (alternatingFaceMapComplex _).map (U.diagonalSectionMap F) ≫
    (alternatingFaceMapComplex _).map (diagonalBaseIso F).hom) 0)

/-- On injectives the diagonal section complex is quasi-isomorphic to
the cochains on the whole levels. -/
theorem sectionAugmentation_quasiIso [Injective F] : QuasiIso (U.sectionAugmentation F) := by
  have := U.diagonalSectionMap_quasiIso F
  unfold sectionAugmentation
  erw [HomologicalComplex.quasiIso_unopFunctor_map_iff, diagonalAugmentation_sections,
    Functor.map_comp, Functor.map_comp]
  exact inferInstanceAs (QuasiIso ((alternatingFaceMapComplex _).map (U.diagSectionsIso F).inv ≫
    (alternatingFaceMapComplex _).map (U.diagonalSectionMap F) ≫
    (alternatingFaceMapComplex _).map (diagonalBaseIso F).hom))

/-- Pulling back from the base commutes with further refinement. -/
@[reassoc]
theorem sectionAugmentation_refinement {V : SimplicialHypercover X} (φ : V ⟶ U) :
    U.sectionAugmentation F ≫ (sectionCochains F.obj).map φ.op = V.sectionAugmentation F := by
  apply HomologicalComplex.Hom.ext
  funext n
  let t := op ⦋n⦌
  let a := ((diagonalOpens X).map φ).app t
  have e : a ≫ U.diagonalAugmentation.app t = V.diagonalAugmentation.app t := by
    exact whole_hom_ext (Category.id_comp (𝟙 t))
  change F.obj.map (U.diagonalAugmentation.app t).op ≫ F.obj.map a.op =
    F.obj.map (V.diagonalAugmentation.app t).op
  rw [← F.obj.map_comp, ← op_comp, e]

variable {F} {G : AbelianSheaf X}

/-- Pulling back from the base is natural in the coefficients. -/
@[reassoc]
theorem sectionAugmentation_naturality (g : F ⟶ G) :
    U.sectionAugmentation F ≫ (sectionCochainsMap g.hom).app (op U) =
      wholeCochainsMap g ≫ U.sectionAugmentation G := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact g.hom.naturality (U.diagonalAugmentation.app (op ⦋n⦌)).op

end EtaleHomotopy.SimplicialHypercover

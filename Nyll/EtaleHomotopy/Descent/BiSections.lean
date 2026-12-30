/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.BiOpens
public import Nyll.EtaleHomotopy.Site.RestrictionInjective

/-!
# Comparison on the diagonal of the section diagram

A row of the bisimplicial object in the opposite category of abelian
groups computes the sections over one hypercover of a level. The
degree-zero comparison holds for any sheaf and the comparison in every
degree holds on injectives.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

open EtaleOpen Bisimplicial

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X) (F : AbelianSheaf X)

/-- The bisimplicial diagram of sections, with arrows reversed. -/
abbrev biSections : SimplicialObject (SimplicialObject Ab.{u + 1}ᵒᵖ) :=
  U.biOpens ⋙ (SimplicialObject.whiskering _ _).obj F.obj.rightOp

/-- The two-variable augmentation on sections. -/
def biSectionMap : U.biSections F ⟶
    (whole X ⋙ F.obj.rightOp) ⋙ SimplicialObject.const _ where
  app s := (U.row s).rowAugmentation ((restrictSheaf X s Ab).obj F)
  naturality {s t} a := by
    apply NatTrans.ext
    funext n
    let G := F.obj.rightOp
    change G.map ((U.biOpens.map a).app n) ≫ G.map ((U.biAugmentation.app t).app n) =
      G.map ((U.biAugmentation.app s).app n) ≫ G.map ((whole X).map a)
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (NatTrans.congr_app (U.biAugmentation.naturality a) n)

/-- Each component of the augmentation is an epimorphism in the opposite category. -/
theorem biSectionMap_epi : Epi (U.biSectionMap F) := by
  rw [NatTrans.epi_iff_epi_app]
  intro s
  exact (U.row s).rowAugmentation_epi ((restrictSheaf X s Ab).obj F)

/-- Cut down to the diagonal in both simplicial directions. -/
abbrev diagonalSectionMap := (diag _).map (U.biSectionMap F)

/-- An isomorphism in degree zero after restricting to the diagonal. -/
theorem diagonalSectionMap_zero :
    QuasiIsoAt ((alternatingFaceMapComplex _).map (U.diagonalSectionMap F)) 0 := by
  have := U.biSectionMap_epi F
  apply quasiIsoAt_zero_diag_of_epi
  · exact (U.row (op ⦋0⦌)).rowAugmentation_quasiIsoAt_zero
      ((restrictSheaf X (op ⦋0⦌) Ab).obj F)
  · let A := op (F.obj.obj (op ((whole X).obj (op ⦋0⦌))))
    let e := (SimplicialObject.Augmented.ExtraDegeneracy.const A).homotopyEquiv
    have z := (quasiIsoAt_iff_exactAt' e.hom 1
      (ChainComplex.exactAt_succ_single_obj _ 0)).mp inferInstance
    exact z.isZero_homology.epi _

/-- On injective sheaves the diagonal computes the cohomology of the whole levels. -/
theorem diagonalSectionMap_quasiIso [Injective F] :
    QuasiIso ((alternatingFaceMapComplex _).map (U.diagonalSectionMap F)) := by
  have := U.biSectionMap_epi F
  apply quasiIso_diag_of_epi
  intro s
  have := (restrictSheaf X s Ab.{u + 1}).injective_obj F
  exact (U.row s).rowAugmentation_quasiIso ((restrictSheaf X s Ab).obj F)

end EtaleHomotopy.SimplicialHypercover

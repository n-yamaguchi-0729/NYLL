/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedLocalDiagram
public import Nyll.EtaleHomotopy.Comparison.SliceReindex

/-!
# Comparing rigid and pointed local cohomology

The comparison is induced by the functor forgetting the extra rigid
markings. On the slices over the chosen stage, the models of the
coefficients differ only by their canonical pointed identifications.
The section comparison over the unsliced diagrams therefore gives an
isomorphism on the colimits of local cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.PointedBase

open Comparison

variable {P : PointFamily.{u}} {i : P.ι} (X : PointedBase P i)
  {U : HRR P X.right.obj} {L : LocalSystem ((HRR.diagram X.right).obj U) Ab.{u}}
  (M : AbelianSystemModel (HRR.ordinary X.right U) L) (n : ℕ)

/-- The pointed diagram at the image of the stage of definition. -/
abbrev pointedLocalDiagram :
    (PointedHR.slice (X.pointedCover U))ᵒᵖ ⥤ Ab.{u + 1} :=
  PointedHR.localDiagram (U := X.pointedCover U) M n

/-- Comparison with sections on the rigid slice, using the given identification
of the system with the one induced by the sheaf. -/
def rigidSectionIso :
    (localCoefficientDiagram X.right liftAb U n).obj L ≅
      (Over.forget U).op ⋙ sectionDiagram X.right M.sheaf n := by
  have : liftAb.{u}.PreservesHomology := Functor.preservesHomologyOfExact _
  exact (localCoefficientDiagram X.right liftAb U n).mapIso M.iso ≪≫
    localCohomologyDiagramIso X.right liftAb M.frame n

/-- The diagram on the rigid slice is the reindexed pointed diagram. -/
def rigidDiagramIso :
    (localCoefficientDiagram X.right liftAb U n).obj L ≅
      (Over.post (X := U) X.toPointedHR).op ⋙ X.pointedLocalDiagram M n :=
  X.rigidSectionIso M n ≪≫
    Functor.isoWhiskerLeft (Over.post (X := U) X.toPointedHR).op
      (PointedHR.localDiagramIso (U := X.pointedCover U) M n).symm

theorem isIso_pre_pointedLocalDiagram :
    IsIso (colimit.pre (X.pointedLocalDiagram M n) (Over.post (X := U) X.toPointedHR).op) := by
  have h : IsIso (colimit.pre ((PointedHR.forget X.basePoint).op ⋙
      SimplicialHR.sectionCohomology M.sheaf.obj n) X.toPointedHR.op) := by
    rw [← X.cohomologyComparison_hom]
    exact ((X.cohomologyComparison n).app M.sheaf).isIso_hom
  exact isIso_pre_of_iso (Over.post (X := U) X.toPointedHR).op
    (PointedHR.localDiagramIso (U := X.pointedCover U) M n)
    (isIso_pre_over X.toPointedHR U _ h)

/-- Pullback on continuous cohomology with local coefficients along the
comparison of the pointed hypercover type with the rigid étale type. -/
def localComparison :
    (ProSSet.localCohomology (EtaleHomotopy.etaleType X.right) U n).obj L ⟶
      colimit (X.pointedLocalDiagram M n) := by
  let a := colim.map (X.rigidDiagramIso M n).hom
  exact a ≫ colimit.pre (X.pointedLocalDiagram M n) (Over.post (X := U) X.toPointedHR).op

/-- The comparison on local coefficients is invertible. -/
theorem isIso_localComparison : IsIso (X.localComparison M n) := by
  have := X.isIso_pre_pointedLocalDiagram M n
  exact inferInstanceAs (IsIso (colim.map (X.rigidDiagramIso M n).hom ≫
    colimit.pre (X.pointedLocalDiagram M n) (Over.post (X := U) X.toPointedHR).op))

end EtaleHomotopy.PointedBase

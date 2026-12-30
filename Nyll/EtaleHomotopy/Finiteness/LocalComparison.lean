/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.PointedCohomology
public import Nyll.EtaleHomotopy.Comparison.PointedLocalDiagram
public import Nyll.EtaleHomotopy.Comparison.SliceReindex

/-!
# Twisted cohomology on pointed noetherian hypercovers

Restrict the pointed local cohomology diagram to the slice over the
chosen noetherian stage. The comparison of section cohomology on the
whole pointed indexing diagram passes to slices. A geometric model
of the coefficients then identifies it with the comparison on local
cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedNHR

open Comparison

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {P : PointFamily.{u}} {i : P.ι} {x : P.spec i ⟶ X _⦋0⦌} (U : PointedNHR x)
  {L : LocalSystem (components.obj U.obj.as.cover.diagonal) Ab.{u}}
  (M : AbelianSystemModel U.obj.as.cover L) (n : ℕ)

/-- The local cohomology diagram over a noetherian stage. -/
def localDiagram : (Over U)ᵒᵖ ⥤ Ab.{u + 1} :=
  (Over.post (X := U) (noetherianPointedHypercover x).ι).op ⋙
    PointedHR.localDiagram (U := U.obj.as) M n

/-- Restriction of a local system stage to the genuine noetherian subdiagram,
followed by the resulting comparison on continuous cohomology. -/
def localComparison :
    colimit (localDiagram U M n) ⟶ colimit (PointedHR.localDiagram (U := U.obj.as) M n) :=
  colimit.pre (PointedHR.localDiagram (U := U.obj.as) M n)
    (Over.post (X := U) (noetherianPointedHypercover x).ι).op

/-- The comparison sends a representative to the same class in the larger diagram. -/
@[reassoc]
theorem ι_localComparison (V : Over U) :
    colimit.ι (localDiagram U M n) (op V) ≫ localComparison U M n =
      colimit.ι (PointedHR.localDiagram (U := U.obj.as) M n)
        (op ((Over.post (X := U) (noetherianPointedHypercover x).ι).obj V)) :=
  colimit.ι_pre (PointedHR.localDiagram (U := U.obj.as) M n)
    (Over.post (X := U) (noetherianPointedHypercover x).ι).op (op V)

/-- The inclusion induces an isomorphism on cohomology with these local
coefficients in every degree. -/
theorem isIso_localComparison (hb : NoetherianLevels X) :
    IsIso (localComparison U M n) := by
  have := isCofiltered hb x
  have h : IsIso (colimit.pre ((PointedHR.forget x).op ⋙
      SimplicialHR.sectionCohomology M.sheaf.obj n) (noetherianPointedHypercover x).ι.op) := by
    rw [← cohomologyComparison_hom hb]
    exact ((cohomologyComparison hb x n).app M.sheaf).isIso_hom
  exact isIso_pre_of_iso (Over.post (X := U) (noetherianPointedHypercover x).ι).op
    (PointedHR.localDiagramIso (U := U.obj.as) M n)
    (isIso_pre_over (noetherianPointedHypercover x).ι U _ h)

end EtaleHomotopy.PointedNHR

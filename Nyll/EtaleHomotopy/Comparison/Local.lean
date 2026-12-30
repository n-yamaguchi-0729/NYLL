/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.LocalDiagram
public import Nyll.EtaleHomotopy.Comparison.AbelianFrame

/-!
# Cohomology of the étale type with local coefficients

Apply the comparison of diagrams over a trivializing rigid stage.
Forgetting that stage is final after passing to opposites, so the
resulting colimit is identified with étale cohomology by rigid descent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy

open EtaleFrame

variable {P : PointFamily.{u}} (X : P.Base) {U : HRR P X.obj} {F : AbelianSheaf X.obj}

namespace Comparison

variable {D : Type*} [Category* D] [Abelian D] [HasProducts.{u} D]
  (T : D ⥤ Ab.{u + 1}) [T.Full] [T.Faithful] [T.Additive] [PreservesLimitsOfSize.{u, u} T]
  [T.PreservesHomology] {A : D}
  (e : EtaleFrame F.obj (HRR.ordinary X U).vertexOpen (T.obj A)) (n : ℕ)

/-- Comparison with étale cohomology, allowing a change of universe. -/
def localCohomologyComparison :
    colimit ((localCoefficientDiagram X T U n).obj (vertexSystem X T e)) ≅
      (cohomology X.obj n).obj F :=
  colim.mapIso (localCohomologyDiagramIso X T e n) ≪≫
    Functor.Final.colimitIso (Over.forget U).op (sectionDiagram X F n) ≪≫
      (HRR.hypercoverCohomologyIso X n).app F

/-- The comparison on a class defined at a single stage. -/
@[reassoc]
theorem localCohomologyComparisonι {V : HRR P X.obj} (i : V ⟶ U) :
    colimit.ι ((localCoefficientDiagram X T U n).obj (vertexSystem X T e)) (op (Over.mk i)) ≫
      (localCohomologyComparison X T e n).hom =
        (localCohomologyDiagramIso X T e n).hom.app (op (Over.mk i)) ≫
          SimplicialHR.cohomologyι (HRR.toSimplicialHR X) F n V ≫
            (HRR.hypercoverCohomologyIso X n).hom.app F := by
  let g := (localCohomologyDiagramIso X T e n).hom
  let h := (HRR.hypercoverCohomologyIso X n).hom.app F
  let J := (Over.forget U).op
  let S := sectionDiagram X F n
  exact (colimit.ι_map_assoc g (op (Over.mk i))
    ((Functor.Final.colimitIso J S).hom ≫ h)).trans
    (congrArg (g.app (op (Over.mk i)) ≫ ·)
      (Functor.Final.ι_colimitIso_hom_assoc J S (op (Over.mk i)) h))

end Comparison

open Comparison

/-- Continuous cohomology with local coefficients on the étale topological
type agrees with cohomology of the corresponding locally constant abelian
sheaf. The frame may be chosen over any trivializing rigid stage. -/
def etaleTypeLocalCohomologyIso {A : Ab.{u}}
    (e : EtaleFrame F.obj (HRR.ordinary X U).vertexOpen (liftAb.obj A)) (n : ℕ) :
    (ProSSet.localCohomology (etaleType X) U n).obj (vertexSystem X liftAb e) ≅
      (cohomology X.obj n).obj F := by
  have : liftAb.{u}.PreservesHomology := Functor.preservesHomologyOfExact _
  exact localCohomologyComparison X liftAb e n

/-- The comparison for arbitrary groups in the coefficient universe
of the étale site, expressed without a universe change. -/
def etaleTypeLargeLocalCohomologyIso {A : Ab.{u + 1}}
    (e : EtaleFrame F.obj (HRR.ordinary X U).vertexOpen A) (n : ℕ) :
    colimit ((Over.post (HRR.diagram X)).op ⋙
      (LocalSystem.overCohomology _ _ n).obj (vertexSystem X (𝟭 Ab.{u + 1}) e)) ≅
      (cohomology X.obj n).obj F := by
  have : (𝟭 Ab.{u + 1}).PreservesHomology := Functor.preservesHomologyOfExact _
  exact localCohomologyComparison X (𝟭 Ab.{u + 1}) e n

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameClass
public import Nyll.EtaleHomotopy.Comparison.LocalCochains
public import Nyll.EtaleHomotopy.Descent.RefinementRigidComparison
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Continuous

/-!
# Local-coefficient comparison over a rigid stage

Over any stage trivializing the sheaf, the diagrams of simplicial
cohomology with pulled-back coefficients and of hypercover cohomology
are naturally isomorphic. We allow both small coefficient groups and
groups in the coefficient universe of the étale site.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe u

namespace EtaleHomotopy.Comparison

open SimplicialHypercover EtaleFrame

variable {P : PointFamily.{u}} (X : P.Base) {D : Type*} [Category* D] [Abelian D]
  [HasProducts.{u} D] (T : D ⥤ Ab.{u + 1})

/-- The cohomology diagram over a rigid stage, allowing a universe
change of coefficient groups. -/
def localCoefficientDiagram (U : HRR P X.obj) (n : ℕ) :
    LocalSystem ((HRR.diagram X).obj U) D ⥤ (Over U)ᵒᵖ ⥤ Ab.{u + 1} :=
  LocalSystem.overCohomology _ _ n ⋙
    (Functor.whiskeringLeft _ _ _).obj (Over.post (HRR.diagram X)).op ⋙
    (Functor.whiskeringRight _ _ _).obj T

/-- The rigid diagram computing the hypercover cohomology of a sheaf. -/
abbrev sectionDiagram (F : AbelianSheaf X.obj) (n : ℕ) :
    (HRR P X.obj)ᵒᵖ ⥤ Ab.{u + 1} :=
  (HRR.toSimplicialHR X).op ⋙ SimplicialHR.sectionCohomology F.obj n

variable [T.Full] [T.Faithful] [T.Additive] [PreservesLimitsOfSize.{u, u} T]
  {U : HRR P X.obj} {F : AbelianSheaf X.obj} {A : D}
  (e : EtaleFrame F.obj (HRR.ordinary X U).vertexOpen (T.obj A))

/-- Naturality of the local cochain comparison on the slice over a rigid stage. -/
def localCochainsDiagramIso :
    (Over.post (HRR.diagram X)).op ⋙ (vertexSystem X T e).over ⋙
      alternatingCofaceMapComplex D ⋙ T.mapHomologicalComplex (ComplexShape.up ℕ) ≅
    (Over.forget U).op ⋙ (HRR.forget X).op ⋙ sectionCochains F.obj :=
  NatIso.ofComponents (fun V ↦ localCochainsIso T e ((HRR.forget X).map V.unop.hom))
    fun {V _} f ↦
      localCochainsIso_refine T e ((HRR.forget X).map V.unop.hom)
        ((HRR.forget X).map f.unop.left)
        (((HRR.forget X).map_comp _ _).symm.trans
          (congrArg (HRR.forget X).map (Over.w f.unop)))
        (((HRR.diagram X).map_comp _ _).symm.trans
          (congrArg (HRR.diagram X).map (Over.w f.unop)))

variable [T.PreservesHomology]

/-- Change of coefficient universe commutes with cohomology of complexes. -/
def liftHomologyIso (n : ℕ) :
    HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n ⋙ T ≅
      T.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n :=
  Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor D
    (ComplexShape.up ℕ) n) (ShortComplex.homologyFunctorIso T).symm

/-- The diagram of local cohomology is the restriction of the diagram
of cohomology of diagonal sections. -/
def localCohomologyDiagramIso (n : ℕ) :
    (localCoefficientDiagram X T U n).obj (vertexSystem X T e) ≅
      (Over.forget U).op ⋙ sectionDiagram X F n :=
  Functor.isoWhiskerLeft ((Over.post (HRR.diagram X)).op ⋙
    (vertexSystem X T e).over ⋙ alternatingCofaceMapComplex D) (liftHomologyIso T n) ≪≫
      Functor.isoWhiskerRight (localCochainsDiagramIso X T e)
        (HomologicalComplex.homologyFunctor _ _ n)

end EtaleHomotopy.Comparison

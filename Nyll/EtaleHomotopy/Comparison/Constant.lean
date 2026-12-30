/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ConstantCochains
public import Nyll.EtaleHomotopy.Descent.RefinementRigidComparison
public import Nyll.EtaleHomotopy.Pro.Cohomology.Continuous
public import Nyll.EtaleHomotopy.TopologicalType.Functor

/-!
# Constant-coefficient comparison for the étale topological type

Evaluate continuous cohomology on the rigid presentation of the étale
topological type. The complex at each stage computes the cohomology
of sections of the constant sheaf on the diagonal. Taking the filtered
colimit and applying rigid descent gives the comparison in all degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} (X : P.Base) (M : Ab.{u})

namespace Comparison

open SimplicialHypercover

/-- The coefficient sheaf for a small abelian group on the simplicial étale site. -/
abbrev constantCoefficients : AbelianSheaf X.obj :=
  (constantSheaf (etaleTopology X.obj) Ab.{u + 1}).obj (liftAb.obj M)

/-- The comparison of cochain complexes on the entire rigid diagram. -/
def constantCochainsDiagramIso :
    (HRR.diagram X).op ⋙ simplicialCochains M ⋙ liftedCochains ≅
      (HRR.forget X).op ⋙ sectionCochains (constantCoefficients X M).obj := by
  let e : (HRR.diagram X).op ⋙ simplicialCochains M ⋙ liftedCochains ≅
      (HRR.forget X).op ⋙ sectionCochains (componentSections X.obj (liftAb.obj M)) :=
    NatIso.ofComponents (fun U ↦ constantCochainsIso M (HRR.ordinary X U.unop))
      (fun f ↦ constantCochainsIso_naturality M ((HRR.forget X).map f.unop))
  let g := ((constantSheafComponentsIso X.obj).app (liftAb.obj M)).symm
  exact e ≪≫ Functor.isoWhiskerLeft (HRR.forget X).op
    ((sectionCochainsFunctor X.obj Ab.{u + 1}).mapIso ((sheafToPresheaf _ _).mapIso g))

/-- The corresponding simplicial and sheaf cohomology diagrams. -/
def constantCohomologyDiagramIso (n : ℕ) :
    (HRR.diagram X).op ⋙ simplicialCohomology M n ⋙ liftAb ≅
      (HRR.toSimplicialHR X).op ⋙ SimplicialHR.sectionCohomology
        (constantCoefficients X M).obj n :=
  Functor.isoWhiskerLeft ((HRR.diagram X).op ⋙ simplicialCochains M) (liftedHomologyIso n) ≪≫
    Functor.isoWhiskerRight (constantCochainsDiagramIso X M)
      (HomologicalComplex.homologyFunctor _ _ n)

end Comparison

open Comparison

/-- The continuous cohomology of the étale topological type with constant
coefficients agrees with étale cohomology of the constant sheaf. -/
def etaleTypeCohomologyIso (n : ℕ) :
    (ProSSet.continuousCohomology M n).obj (op (etaleType X)) ≅
      (cohomology X.obj n).obj (constantCoefficients X M) :=
  colim.mapIso (constantCohomologyDiagramIso X M n) ≪≫
    (HRR.hypercoverCohomologyIso X n).app (constantCoefficients X M)

/-- On a class represented at one rigid hypercover the comparison first
uses the function on components and then cohomological descent. -/
@[reassoc]
theorem cohomologyι_etaleTypeCohomologyIso (n : ℕ) (U : HRR P X.obj) :
    ProSSet.cohomologyι M n (etaleType X) U ≫ (etaleTypeCohomologyIso X M n).hom =
      (constantCohomologyDiagramIso X M n).hom.app (op U) ≫
        SimplicialHR.cohomologyι (HRR.toSimplicialHR X) (constantCoefficients X M) n U ≫
          (HRR.hypercoverCohomologyIso X n).hom.app (constantCoefficients X M) :=
  colimit.ι_map_assoc (constantCohomologyDiagramIso X M n).hom (op U)
    ((HRR.hypercoverCohomologyIso X n).hom.app (constantCoefficients X M))

end EtaleHomotopy

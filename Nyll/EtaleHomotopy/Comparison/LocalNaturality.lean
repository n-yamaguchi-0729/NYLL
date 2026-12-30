/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.Local
public import Mathlib.CategoryTheory.CommSq

/-!
# Naturality of the local-coefficient comparison

A map of sheaves acts simplex by simplex in the chosen vertex
coordinates. The resulting square on cochains is compatible with
cohomology, passage to the filtered colimit and rigid descent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe u

namespace EtaleHomotopy

open EtaleFrame SimplicialHypercover

variable {P : PointFamily.{u}} (X : P.Base) {U : HRR P X.obj} {F G : AbelianSheaf X.obj}

namespace Comparison

variable {D : Type*} [Category* D] [Abelian D] [HasProducts.{u} D]
  (T : D ⥤ Ab.{u + 1}) [T.Full] [T.Faithful] [T.Additive] [PreservesLimitsOfSize.{u, u} T]
  [T.PreservesHomology] {A B : D}
  (e : EtaleFrame F.obj (HRR.ordinary X U).vertexOpen (T.obj A))
  (d : EtaleFrame G.obj (HRR.ordinary X U).vertexOpen (T.obj B))
  (f : F ⟶ G) (n : ℕ)

/-- A map of coefficient sheaves acting on the rigid section diagram. -/
abbrev sectionDiagramMap : sectionDiagram X F n ⟶ sectionDiagram X G n :=
  Functor.whiskerLeft (HRR.toSimplicialHR X).op
    ((presheafRefinementComplex X.obj Ab.{u + 1}).cohomologyMap n f.hom)

theorem localCohomologyDiagramIso_coefficients :
    CommSq ((localCoefficientDiagram X T U n).map
        (frameSystemMap (HRR.ordinary X U) T e d f.hom))
      (localCohomologyDiagramIso X T e n).hom (localCohomologyDiagramIso X T d n).hom
      (Functor.whiskerLeft (Over.forget U).op (sectionDiagramMap X f n)) := by
  refine ⟨NatTrans.ext (funext fun V ↦ ?_)⟩
  let g := (alternatingCofaceMapComplex D).map
    (LocalSystem.changeMap ((LocalSystem.pullbackFunctor D
      ((HRR.diagram X).map V.unop.hom)).map (frameSystemMap (HRR.ordinary X U) T e d f.hom)))
  let H := HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
  have h := CommSq.mk (localCochainsIso_change T e d ((HRR.forget X).map V.unop.hom) f.hom)
  exact ((CommSq.mk ((liftHomologyIso T n).hom.naturality g)).vert_comp (H.map_commSq h)).w

/-- Comparison commutes with coefficient morphisms, including changes
of the chosen vertex trivialization. -/
theorem localCohomologyComparison_naturality :
    colim.map ((localCoefficientDiagram X T U n).map
        (frameSystemMap (HRR.ordinary X U) T e d f.hom)) ≫
      (localCohomologyComparison X T d n).hom =
    (localCohomologyComparison X T e n).hom ≫ (cohomology X.obj n).map f := by
  have h := localCohomologyDiagramIso_coefficients X T e d f n
  have k := CommSq.mk ((Functor.Final.colimIso (E := Ab.{u + 1}) (Over.forget U).op).hom.naturality
    (sectionDiagramMap X f n))
  have l := CommSq.mk ((HRR.hypercoverCohomologyIso X n).hom.naturality f)
  exact ((colim.map_commSq h).vert_comp (k.vert_comp l)).w

end Comparison

open Comparison

/-- Naturality of the comparison with continuous local cohomology. -/
@[reassoc]
theorem etaleTypeLocalCohomologyIso_naturality {A B : Ab.{u}}
    (e : EtaleFrame F.obj (HRR.ordinary X U).vertexOpen (liftAb.obj A))
    (d : EtaleFrame G.obj (HRR.ordinary X U).vertexOpen (liftAb.obj B))
    (f : F ⟶ G) (n : ℕ) :
    (ProSSet.localCohomology (etaleType X) U n).map
        (frameSystemMap (HRR.ordinary X U) liftAb e d f.hom) ≫
      (etaleTypeLocalCohomologyIso X d n).hom =
    (etaleTypeLocalCohomologyIso X e n).hom ≫ (cohomology X.obj n).map f := by
  have : liftAb.{u}.PreservesHomology := Functor.preservesHomologyOfExact _
  exact localCohomologyComparison_naturality X liftAb e d f n

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.Coefficient
public import Nyll.EtaleHomotopy.Comparison.Constant
public import Mathlib.CategoryTheory.CommSq

/-!
# Naturality of the constant-coefficient comparison

A change of coefficients acts on functions on components by
postcomposition. This is compatible with the cochain identifications
on the rigid diagram, hence also with the cohomology comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {M N : Ab.{u}} (f : M ⟶ N)

namespace Comparison

open SimplicialHypercover

/-- The lifted product comparisons preserve coefficient maps. -/
theorem constantCochainsIso_coefficients {Y : SimplicialObject Scheme.{u}}
    [LocallyNoetherianLevels Y] (U : SimplicialHypercover Y) :
    liftedCochains.map ((simplicialCochainsFunctor.map f).app (op (components.obj U.diagonal))) ≫
      (constantCochainsIso N U).hom =
        (constantCochainsIso M U).hom ≫
          (sectionCochainsMap ((componentSheafFunctor Y).map (liftAb.map f)).hom).app (op U) := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine componentEval_ext N U (n := n) fun x ↦ ?_
  let K := components.obj U.diagonal
  let g := ((simplicialCochainsFunctor.map f).app (op K)).f n
  let r := ((sectionCochainsMap ((componentSheafFunctor Y).map (liftAb.map f)).hom).app (op U)).f n
  have h : r ≫ componentEval N U x = componentEval M U x ≫ liftAb.map f := rfl
  change (liftAb.map g ≫ (constantDegreeIso N U n).hom) ≫ componentEval N U x =
    ((constantDegreeIso M U n).hom ≫ r) ≫ componentEval N U x
  erw [Category.assoc, Category.assoc, constantDegreeIso_hom_eval, ← Functor.map_comp,
    simplicialCochainsMap_eval f K x, h, constantDegreeIso_hom_eval_assoc, Functor.map_comp]
  rfl

variable {P : PointFamily.{u}} (X : P.Base)

/-- Map of constant étale sheaves induced by a homomorphism of small abelian groups. -/
abbrev constantCoefficientsMap : constantCoefficients X M ⟶ constantCoefficients X N :=
  (constantSheaf (etaleTopology X.obj) Ab.{u + 1}).map (liftAb.map f)

theorem constantCochainsDiagramIso_coefficients (U : HRR P X.obj) :
    liftedCochains.map ((simplicialCochainsFunctor.map f).app (op ((HRR.diagram X).obj U))) ≫
      (constantCochainsDiagramIso X N).hom.app (op U) =
        (constantCochainsDiagramIso X M).hom.app (op U) ≫
          (sectionCochainsMap (constantCoefficientsMap f X).hom).app (op (HRR.ordinary X U)) := by
  let V := HRR.ordinary X U
  let E := sheafToPresheaf (etaleTopology X.obj) Ab.{u + 1} ⋙
    sectionCochainsFunctor X.obj Ab.{u + 1} ⋙ (evaluation _ _).obj (op V)
  let e := Functor.isoWhiskerRight (constantSheafComponentsIso X.obj).symm E
  let g := liftedCochains.map ((simplicialCochainsFunctor.map f).app
    (op ((HRR.diagram X).obj U)))
  change g ≫ (constantCochainsIso N V).hom ≫ e.hom.app (liftAb.obj N) =
    ((constantCochainsIso M V).hom ≫ e.hom.app (liftAb.obj M)) ≫
      E.map (constantCoefficientsMap f X)
  have h : g ≫ (constantCochainsIso N V).hom = (constantCochainsIso M V).hom ≫
      E.map ((componentSheafFunctor X.obj).map (liftAb.map f)) :=
    constantCochainsIso_coefficients f V
  erw [← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg ((constantCochainsIso M V).hom ≫ ·) (e.hom.naturality (liftAb.map f))

@[reassoc]
theorem constantCohomologyDiagramIso_coefficients (n : ℕ) (U : HRR P X.obj) :
    liftAb.map (((simplicialCohomologyFunctor n).map f).app (op ((HRR.diagram X).obj U))) ≫
      (constantCohomologyDiagramIso X N n).hom.app (op U) =
        (constantCohomologyDiagramIso X M n).hom.app (op U) ≫
          HomologicalComplex.homologyMap
            ((sectionCochainsMap (constantCoefficientsMap f X).hom).app
              (op (HRR.ordinary X U))) n := by
  let K := (HRR.diagram X).obj U
  let g := (simplicialCochainsFunctor.map f).app (op K)
  let e := liftedHomologyIso.{u} n
  let H := HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
  have h := CommSq.mk (constantCochainsDiagramIso_coefficients f X U)
  exact ((CommSq.mk (e.hom.naturality g)).vert_comp (H.map_commSq h)).w

private theorem continuousCohomologyMap_eq (n : ℕ) :
    ((ProSSet.continuousCohomologyFunctor n).map f).app (op (etaleType X)) =
      colim.map (Functor.whiskerLeft (HRR.diagram X).op
        (Functor.whiskerRight ((simplicialCohomologyFunctor n).map f) liftAb)) := by
  refine Pro.extend_hom_ext (simplicialCohomology M n ⋙ liftAb) (etaleType X) fun U ↦ ?_
  exact (ProSSet.cohomologyι_coefficients f n (etaleType X) U).trans
    (ι_colimMap (Functor.whiskerLeft (HRR.diagram X).op
      (Functor.whiskerRight ((simplicialCohomologyFunctor n).map f) liftAb)) (op U)).symm

end Comparison

open Comparison

variable {P : PointFamily.{u}} (X : P.Base) (n : ℕ)

/-- The constant-coefficient comparison is natural in the coefficient group. -/
@[reassoc]
theorem etaleTypeCohomologyIso_naturality :
    ((ProSSet.continuousCohomologyFunctor n).map f).app (op (etaleType X)) ≫
      (etaleTypeCohomologyIso X N n).hom =
        (etaleTypeCohomologyIso X M n).hom ≫ (cohomology X.obj n).map
          (constantCoefficientsMap f X) := by
  let g := Functor.whiskerLeft (HRR.diagram X).op
    (Functor.whiskerRight ((simplicialCohomologyFunctor n).map f) liftAb)
  let h := Functor.whiskerLeft (HRR.toSimplicialHR X).op
    ((SimplicialHypercover.presheafRefinementComplex X.obj Ab.{u + 1}).cohomologyMap n
      (constantCoefficientsMap f X).hom)
  have s : CommSq g (constantCohomologyDiagramIso X M n).hom
      (constantCohomologyDiagramIso X N n).hom h :=
    ⟨NatTrans.ext (funext fun U ↦ constantCohomologyDiagramIso_coefficients f X n U.unop)⟩
  have s' := CommSq.mk ((HRR.hypercoverCohomologyIso X n).hom.naturality
    (constantCoefficientsMap f X))
  refine (congrArg (· ≫ (etaleTypeCohomologyIso X N n).hom)
    (continuousCohomologyMap_eq f X n)).trans ?_
  exact ((colim.map_commSq s).vert_comp s').w

/-- Functorial comparison between continuous and étale cohomology. -/
def etaleTypeCohomologyNatIso :
    ProSSet.continuousCohomologyFunctor n ⋙ (evaluation _ _).obj (op (etaleType X)) ≅
      liftAb ⋙ constantSheaf (etaleTopology X.obj) Ab.{u + 1} ⋙ cohomology X.obj n :=
  NatIso.ofComponents (fun A ↦ etaleTypeCohomologyIso X A n)
    (fun g ↦ etaleTypeCohomologyIso_naturality g X n)

end EtaleHomotopy

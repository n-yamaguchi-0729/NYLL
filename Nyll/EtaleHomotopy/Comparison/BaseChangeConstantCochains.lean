/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeComponent
public import Nyll.EtaleHomotopy.Comparison.BaseChangeDiagram

/-!
# Constant cochain comparison under a map of bases

The degreewise comparison sends the ordinary pullback of simplicial
cochains to pullback of the corresponding sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Comparison

open SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} {f : Y ⟶ X}
  {U : SimplicialHypercover X} {V : SimplicialHypercover Y}
  (φ : V.Hom U f) (M : Ab.{u})

theorem constantCochainsIso_baseChange :
    liftedCochains.map ((simplicialCochains M).map (components.map φ.diagonal).op) ≫
        (constantCochainsIso M V).hom =
      (constantCochainsIso M U).hom ≫
        φ.pullSectionCochains (pullComponentSections f (liftAb.obj M)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine componentEval_ext M V (n := n) fun x ↦ ?_
  let a := components.map φ.diagonal
  let g := ((simplicialCochains M).map a.op).f n
  let r := (φ.pullSectionCochains (pullComponentSections f (liftAb.obj M))).f n
  have h : r ≫ componentEval M V x = componentEval M U (a.app _ x) := by
    have k := (schemeComponents.map_comp (φ.diagonalBaseMap (op ⦋n⦌)).left
      (SiteMap.fst f (U.diagonalOpen (op ⦋n⦌)))).symm.trans
        (schemeComponents.congr_map (φ.diagonalBaseMap_fst _))
    exact congrArg (componentEval M U) (ConcreteCategory.congr_hom k x)
  change (liftAb.map g ≫ (constantDegreeIso M V n).hom) ≫ componentEval M V x =
    ((constantDegreeIso M U n).hom ≫ r) ≫ componentEval M V x
  erw [Category.assoc, Category.assoc, constantDegreeIso_hom_eval, ← Functor.map_comp,
    simplicialCochains_map_eval M a x, h, constantDegreeIso_hom_eval]

variable [LocallyNoetherianLevels X] [LocallyNoetherianLevels Y]

private theorem inverse_component_unit (A : Ab.{u + 1}) :
    ((constantSheafComponentsIso X).inv.app A).hom ≫
        ((siteAdjunction f _).unit.app ((constantSheaf (etaleTopology X) Ab.{u + 1}).obj A)).hom =
      pullComponentSections f A ≫ Functor.whiskerLeft (siteMap f).op
        ((constantSheafComponentsIso Y).inv.app A ≫
          (constantCoefficientsPullback f A).hom).hom := by
  let e := (sheafToPresheaf (etaleTopology X) _).mapIso ((constantSheafComponentsIso X).app A)
  let z := (sheafToPresheaf (etaleTopology Y) _).mapIso
    ((constantCoefficientsPullback f A).symm ≪≫ (constantSheafComponentsIso Y).app A)
  let w := Functor.isoWhiskerLeft (siteMap f).op z
  have t := unit_componentSections f A
  exact (Iso.eq_comp_inv w).mpr
    ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) t).trans (e.inv_hom_id_assoc _)))

theorem constantCochainsDiagramIso_baseChange {P : PointFamily.{u}} {B C : P.Base}
    (g : C ⟶ B) (R : HRR P B.obj) :
    liftedCochains.map ((simplicialCochains M).map
      (HRR.stageMap (X := C) (Y := B) (HRR.pullMap g.hom R)).op) ≫
      (constantCochainsDiagramIso C M).hom.app (op (HRR.pull g.hom R)) ≫
        (sectionCochainsMap (constantCoefficientsPullback g.hom (liftAb.obj M)).hom.hom).app
          (op (HRR.ordinary C (HRR.pull g.hom R))) =
    (constantCochainsDiagramIso B M).hom.app (op R) ≫
      (HRR.ordinaryPullMap g R).pullSectionCochains
        ((siteAdjunction g.hom _).unit.app (constantCoefficients B M)).hom := by
  let a := HRR.ordinaryPullMap g R
  let A := liftAb.obj M
  let x := (constantSheafComponentsIso B.obj).inv.app A
  let y := (constantSheafComponentsIso C.obj).inv.app A ≫ (constantCoefficientsPullback g.hom A).hom
  let η := ((siteAdjunction g.hom _).unit.app (constantCoefficients B M)).hom
  have h := a.pullSectionCochains_comm (pullComponentSections g.hom A) η x.hom y.hom
    (inverse_component_unit A)
  have p := CommSq.mk (constantCochainsIso_baseChange a M)
  have q := CommSq.mk h.symm
  exact (p.vert_comp q).w

end EtaleHomotopy.Comparison

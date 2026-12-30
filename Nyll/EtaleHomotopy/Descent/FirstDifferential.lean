/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.FirstDifferentialGenerator
public import Nyll.EtaleHomotopy.Descent.FirstDifferentialTransport
public import Nyll.EtaleHomotopy.Site.EtaleFirstPagePullback

/-!
# The first differential of the étale spectral sequence

In each row of Friedlander's spectral sequence the differential is
the alternating sum over faces. The individual summands are the
ordinary étale pullbacks followed by the transition maps of the
coefficients. This calculation applies in all cohomological degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open ExactTower.Comparison SimplexResolution

variable {X : SimplicialObject Scheme.{u}} (F : AbelianSheaf X) (p q : ℕ)

/-- On the first page, evaluation is transport by the identity simplex. -/
theorem etaleFirstPage_hom :
    (etaleFirstPage F p q).hom =
      transportSource (restrictSheaf X (op ⦋p⦌) Ab.{u + 1}) _ F _ q
        (levelGenerator X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p) :=
  ConcreteCategory.hom_ext _ _ (etaleFirstPage_apply F p q)

/-- A single face gives the ordinary cohomological transition. -/
theorem etaleFirstPage_face (i : Fin (p + 2)) :
    (etaleFirstPage F p q).hom ≫
        levelCohomologyTransition X (SimplexCategory.δ i).op F q =
      transportSource (restrictSheaf X (op ⦋p + 1⦌) Ab.{u + 1}) _ F _ q
        (faceGenerator X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) p i) := by
  apply ConcreteCategory.hom_ext
  intro x
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let a := (SimplexCategory.δ i).op
  let L := restrictSheaf X (op ⦋p⦌) Ab.{u + 1}
  let M := ordinaryPullback (X.map a)
  let z := levelGenerator X R p
  let b := (ordinaryPullbackConstant (X.map a)).hom.app R
  let α := levelTransition X a
  let y : Ext.{u + 1} ((integerResolution X).obj (p + 1)) F q := x
  have h := transport_natTrans (F := F) (n := q) α (b ≫ M.map z) y
  erw [transport_transport (L := L) (G := M) z b y, Category.assoc] at h
  exact (congrArg (levelCohomologyTransition X a F q) (etaleFirstPage_apply F p q y)).trans h

/-- Friedlander's first differential in bidegree `(p,q)`. -/
@[reassoc]
theorem etaleFirstPage_d :
    ((etaleSpectralSequence F).page 1).d (p, q) (p + 1, q) ≫
        (etaleFirstPage F (p + 1) q).hom =
      (etaleFirstPage F p q).hom ≫
        ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
          levelCohomologyTransition X (SimplexCategory.δ i).op F q := by
  rw [(integerResolution X).extSpectralSequence_firstPage_d, etaleFirstPage_hom F (p + 1)]
  let R := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  refine (transportSource_precomp (restrictSheaf X (op ⦋p + 1⦌) Ab.{u + 1}) F q
    (levelGenerator X R (p + 1)) ((sheafTower X R).d (p + 1))).trans ?_
  rw [levelGenerator_boundary, map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Preadditive.comp_zsmul, etaleFirstPage_face]
  rfl

end EtaleHomotopy

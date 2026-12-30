/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeComparison
public import Nyll.EtaleHomotopy.Comparison.BaseChangeConstantCochains

/-!
# Constant coefficients and base change of the étale type

The map in continuous cohomology induced by the morphism of pro-spaces
agrees with pullback of étale cohomology, via the canonical identification
of the inverse image of a constant sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy

open SimplicialHypercover HRR

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X) (M : Ab.{u}) (n : ℕ)

namespace Comparison

theorem constantCohomologyDiagramIso_baseChange (U : HRR P X.obj) :
    liftAb.map ((simplicialCohomology M n).map
      (stageMap (X := Y) (Y := X) (pullMap f.hom U)).op) ≫
      (constantCohomologyDiagramIso Y M n).hom.app (op (pull f.hom U)) ≫
        HomologicalComplex.homologyMap
          ((sectionCochainsMap (constantCoefficientsPullback f.hom (liftAb.obj M)).hom.hom).app
            (op (ordinary Y (pull f.hom U)))) n =
    (constantCohomologyDiagramIso X M n).hom.app (op U) ≫
      HomologicalComplex.homologyMap ((ordinaryPullMap f U).pullSectionCochains
        ((siteAdjunction f.hom _).unit.app (constantCoefficients X M)).hom) n := by
  let a := (simplicialCochains M).map (stageMap (X := Y) (Y := X) (pullMap f.hom U)).op
  let b := (constantCochainsDiagramIso Y M).hom.app (op (pull f.hom U))
  let c := (sectionCochainsMap (constantCoefficientsPullback f.hom (liftAb.obj M)).hom.hom).app
    (op (ordinary Y (pull f.hom U)))
  let H := HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
  have p := CommSq.mk ((liftedHomologyIso.{u} n).hom.naturality a)
  have q := H.map_commSq (CommSq.mk (constantCochainsDiagramIso_baseChange M f U))
  have t := (p.vert_comp q).w
  rw [H.map_comp b c, ← Category.assoc _ (H.map b)] at t
  exact t

end Comparison

open Comparison

private theorem comparison_square {C : Type*} [Category* C]
    {A A' B B' D D' E F G H I J K : C}
    {x : A ⟶ A'} {y : B ⟶ B'} {a : A ⟶ B} {a' : A' ⟶ B'}
    {b : B ⟶ D} {b' : B' ⟶ D'} {j : D ⟶ K} {k : K ⟶ D'}
    {m : K ⟶ E} {e : D' ⟶ F} {c : D ⟶ G} {r : G ⟶ E} {s : E ⟶ F}
    {p : A ⟶ H} {q : H ⟶ G} {t : H ⟶ I} {u : I ⟶ J}
    {z : A' ⟶ J} {v : J ⟶ F} {d : I ⟶ E}
    (ha : x ≫ a' = a ≫ y) (hb : y ≫ b' = b ≫ j ≫ k)
    (hj : j ≫ m = c ≫ r) (hk : m ≫ s = k ≫ e)
    (hab : a ≫ b ≫ c = p ≫ q) (hp : x ≫ z = p ≫ t ≫ u)
    (hq : t ≫ d = q ≫ r) (hd : d ≫ s = u ≫ v) :
    x ≫ a' ≫ b' ≫ e = x ≫ z ≫ v := by
  rw [← Category.assoc, ha, Category.assoc, ← Category.assoc y, hb, Category.assoc b,
    Category.assoc j, ← hk, ← Category.assoc j, hj, Category.assoc c, ← Category.assoc x,
    hp, Category.assoc p, Category.assoc t, ← hd, ← Category.assoc t, hq, Category.assoc q]
  simpa only [Category.assoc] using congrArg (· ≫ r ≫ s) hab

/-- The constant coefficient comparison is natural under maps of bases. -/
theorem etaleTypeCohomologyIso_baseChange :
    (ProSSet.continuousCohomology M n).map (etaleTypeMap f).op ≫
      (etaleTypeCohomologyIso Y M n).hom ≫
        (cohomology Y.obj n).map (constantCoefficientsPullback f.hom (liftAb.obj M)).hom =
    (etaleTypeCohomologyIso X M n).hom ≫
      (cohomologyPullback f.hom n).app (constantCoefficients X M) := by
  refine Pro.extend_hom_ext (simplicialCohomology M n ⋙ liftAb) (etaleType X) fun U ↦ ?_
  let a := (constantCoefficientsPullback f.hom (liftAb.obj M)).hom
  exact comparison_square
    (ProSSet.cohomologyι_strict M n (X := etaleType Y) (Y := etaleType X)
      (etaleTypeStrictMap f).index (etaleTypeStrictMap f).map U)
    (cohomologyι_etaleTypeCohomologyIso Y M n (pull f.hom U))
    (SimplicialHR.cohomologyι_naturality (toSimplicialHR Y) n a (pull f.hom U))
    ((hypercoverCohomologyIso Y n).hom.naturality a)
    (constantCohomologyDiagramIso_baseChange f M n U)
    (cohomologyι_etaleTypeCohomologyIso X M n U)
    (ι_pullCohomology f (constantCoefficients X M) n U)
    (pullCohomology_iso f (constantCoefficients X M) n)

end EtaleHomotopy

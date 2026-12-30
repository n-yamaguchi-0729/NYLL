/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeComparison
public import Nyll.EtaleHomotopy.Comparison.BaseChangeLocalDiagram

/-!
# Pullback and the comparison for abelian local systems

Represent a local system by a frame on a rigid hypercover.
Pulling its cohomology back along the morphism of étale types agrees
with pulling back the corresponding étale cohomology class.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy

open EtaleFrame HRR

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)
  {U : HRR P X.obj} {F : AbelianSheaf X.obj}

namespace Comparison

private theorem pullback_square {C : Type*} [Category* C]
    {A B D E A' B' D' E' R S R' S' : C}
    {i : A ⟶ A'} {j : B ⟶ B'} {k : D ⟶ D'} {l : R ⟶ R'} {m : S ⟶ S'}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ S} {d : A ⟶ R} {e : R ⟶ S}
    {a' : A' ⟶ B'} {b' : B' ⟶ D'} {c' : D' ⟶ E'} {d' : A' ⟶ E}
    {r : R' ⟶ E} {s : S' ⟶ E'} {u : R' ⟶ S'} {v : E ⟶ E'}
    (ha : i ≫ a' = a ≫ j) (hb : j ≫ b' = b ≫ k) (hc : k ≫ c' = c ≫ m ≫ s)
    (h : a ≫ b ≫ c = d ≫ e) (hd : i ≫ d' = d ≫ l ≫ r)
    (he : l ≫ u = e ≫ m) (hu : u ≫ s = r ≫ v) :
    i ≫ a' ≫ b' ≫ c' = i ≫ d' ≫ v := by
  rw [← Category.assoc, ha, Category.assoc, ← Category.assoc j, hb, Category.assoc b,
    hc, ← Category.assoc i, hd, Category.assoc d, Category.assoc l, ← hu, ← Category.assoc l,
    he, Category.assoc e, ← Category.assoc d, ← h, Category.assoc a, Category.assoc b]

variable {D : Type*} [Category* D] [Abelian D] [HasProducts.{u} D]
  (T : D ⥤ Ab.{u + 1}) [T.Full] [T.Faithful] [T.Additive]
  [PreservesLimitsOfSize.{u, u} T] [T.PreservesHomology]
  {A : D} (e : EtaleFrame F.obj (ordinary X U).vertexOpen (T.obj A))

/-- Trivialization on the inverse image of the original vertex open. -/
def inverseImageFrame : EtaleFrame ((inverseImage f.hom).obj F).obj
    (SiteMap.obj f.hom (ordinary X U).vertexOpen) (T.obj A) :=
  (has_pulled_frame f.hom e (frameModelForAbelian _ _) (frameModelForAbelian _ _)).choose

/-- Trivialization on the vertices of the pulled back rigid hypercover. -/
abbrev pulledVertexFrame : EtaleFrame ((inverseImage f.hom).obj F).obj
    (ordinary Y (pull f.hom U)).vertexOpen (T.obj A) :=
  pullVertexFrame f T (inverseImageFrame f T e)

omit [Abelian D] [HasProducts.{u} D] [T.Additive] [PreservesLimitsOfSize.{u, u} T]
    [T.PreservesHomology] in
theorem vertexSystem_pull :
    vertexSystem Y T (pulledVertexFrame f T e) =
      (vertexSystem X T e).pullback (stagePull f U) :=
  vertexSystem_baseChange f T e (inverseImageFrame f T e) ((siteAdjunction f.hom _).unit.app F).hom
    (has_pulled_frame f.hom e (frameModelForAbelian _ _) (frameModelForAbelian _ _)).choose_spec

/-- The comparison for a local system is natural in the base. -/
theorem localCohomologyComparison_pull (n : ℕ) :
    localCohomologyPull f T (vertexSystem X T e) n ≫
      colim.map ((localCoefficientDiagram Y T (pull f.hom U) n).map
        (eqToHom (vertexSystem_pull f T e).symm)) ≫
      (localCohomologyComparison Y T (pulledVertexFrame f T e) n).hom =
    (localCohomologyComparison X T e n).hom ≫ (cohomologyPullback f.hom n).app F := by
  apply colimit.hom_ext (F := (localCoefficientDiagram X T U n).obj (vertexSystem X T e))
  intro j
  let i := (baseChange P f.hom).map j.unop.hom
  let a := (localCoefficientDiagram Y T (pull f.hom U) n).map
    (eqToHom (vertexSystem_pull f T e).symm)
  have h := localCohomologyDiagramIso_baseChange f j.unop.hom T e (inverseImageFrame f T e)
    ((siteAdjunction f.hom _).unit.app F).hom
    (has_pulled_frame f.hom e (frameModelForAbelian _ _) (frameModelForAbelian _ _)).choose_spec n
  exact pullback_square (ι_localCohomologyPull f T (vertexSystem X T e) n j.unop.hom)
    (colimit.ι_map a (op (Over.mk i)))
    (localCohomologyComparisonι Y T (pulledVertexFrame f T e) n i) h
    (localCohomologyComparisonι X T e n j.unop.hom) (ι_pullCohomology f F n j.unop.left)
    (pullCohomology_iso f F n)

end Comparison

open Comparison

/-- Friedlander's comparison commutes with the cohomology map of the
pro-simplicial morphism induced by a base change. -/
theorem etaleTypeLocalCohomologyIso_baseChange {A : Ab.{u}}
    (e : EtaleFrame F.obj (ordinary X U).vertexOpen (liftAb.obj A)) (n : ℕ) :
    @ProSSet.localCohomologyMap (etaleType Y) (etaleType X) (pull f.hom U) U n
      (etaleTypeMap f) (vertexSystem X liftAb e) (stagePull f U) (etaleTypeMap_app f U).symm ≫
      (ProSSet.localCohomology (etaleType Y) (pull f.hom U) n).map
        (eqToHom (vertexSystem_pull f liftAb e).symm) ≫
      (etaleTypeLocalCohomologyIso Y (pulledVertexFrame f liftAb e) n).hom =
    (etaleTypeLocalCohomologyIso X e n).hom ≫ (cohomologyPullback f.hom n).app F := by
  have : liftAb.{u}.PreservesHomology := Functor.preservesHomologyOfExact _
  rw [← localCohomologyPull_eq f n (vertexSystem X liftAb e)]
  exact localCohomologyComparison_pull f liftAb e n

end EtaleHomotopy

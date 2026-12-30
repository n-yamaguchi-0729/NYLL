/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeDiagram
public import Nyll.EtaleHomotopy.Comparison.BaseChangeFrameSections
public import Nyll.EtaleHomotopy.Comparison.Local

/-!
# Base change on local cohomology of a rigid stage

The commutative square on sections gives a square of cochain complexes,
and hence one on cohomology after changing the coefficient universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Comparison

open SimplicialHypercover EtaleFrame HRR

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)

/-- The map on components over a rigid stage obtained by base change. -/
abbrev stagePull (U : HRR P X.obj) :
    (diagram Y).obj (pull f.hom U) ⟶ (diagram X).obj U :=
  stageMap (X := Y) (Y := X) (pullMap f.hom U)

variable {U V : HRR P X.obj} (j : V ⟶ U)

theorem stagePull_naturality :
    stagePull f V ≫ (diagram X).map j =
      (diagram Y).map ((baseChange P f.hom).map j) ≫ stagePull f U :=
  ((etaleTypeStrictMap f).map.naturality j).symm

variable {D : Type*} [Category* D] [Abelian D] [HasProducts.{u} D]
  (T : D ⥤ Ab.{u + 1})

/-- Pullback on local cohomology at a refinement of the defining stage. -/
def localCohomologyStagePull (L : LocalSystem ((diagram X).obj U) D) (n : ℕ) :
    ((localCoefficientDiagram X T U n).obj L).obj (op (Over.mk j)) ⟶
      ((localCoefficientDiagram Y T (pull f.hom U) n).obj (L.pullback (stagePull f U))).obj
        (op (Over.mk ((baseChange P f.hom).map j))) :=
  let a := L.pullAlong (stagePull f V) (stagePull_naturality f j)
  let k := (alternatingCofaceMapComplex D ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n ⋙ T).map a
  k

variable [T.Full] [T.Faithful] [T.Additive] [PreservesLimitsOfSize.{u, u} T]
  {A : D} {F : AbelianSheaf X.obj} {G : AbelianSheaf Y.obj}
  (e : EtaleFrame F.obj (ordinary X U).vertexOpen (T.obj A))
  (d : EtaleFrame G.obj (SiteMap.obj f.hom (ordinary X U).vertexOpen) (T.obj A))
  (η : F.obj ⟶ (siteMap f.hom).op ⋙ G.obj)
  (hη : d.const (𝟙 _) = e.const (𝟙 _) ≫ η.app (op (ordinary X U).vertexOpen))

omit [T.Full] [T.Faithful] [T.Additive] [PreservesLimitsOfSize.{u, u} T] [HasProducts.{u} D] in
/-- Trivialization over the rigid pullback stage. -/
abbrev pullVertexFrame :
    EtaleFrame G.obj (ordinary Y (pull f.hom U)).vertexOpen (T.obj A) :=
  d.restrict ((ordinaryPullMap f U).diagonalBaseMap (op ⦋0⦌))

include hη

omit [T.Additive] [PreservesLimitsOfSize.{u, u} T] [HasProducts.{u} D] [Abelian D] in
theorem vertexSystem_baseChange :
    vertexSystem Y T (pullVertexFrame f T d) =
      (vertexSystem X T e).pullback (stagePull f U) :=
  frameSystem_baseChange (ordinaryPullMap f U) T e d η hη

theorem localCochainsIso_baseChange :
    (T.mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((alternatingCofaceMapComplex D).map
        ((vertexSystem X T e).pullAlong (stagePull f V) (stagePull_naturality f j) ≫
          LocalSystem.changeMap ((LocalSystem.pullbackFunctor D
            ((diagram Y).map ((baseChange P f.hom).map j))).map
            (eqToHom (vertexSystem_baseChange f T e d η hη).symm)))) ≫
        (localCochainsIso T (pullVertexFrame f T d)
          ((HRR.forget Y).map ((baseChange P f.hom).map j))).hom =
      (localCochainsIso T e ((HRR.forget X).map j)).hom ≫
        (ordinaryPullMap f V).pullSectionCochains η := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact frameSections_baseChange (ordinaryPullMap f V) (ordinaryPullMap f U)
    ((HRR.forget Y).map ((baseChange P f.hom).map j)) ((HRR.forget X).map j)
    (ordinaryPullMap_naturality f j) T e d η hη (stagePull_naturality f j) ⦋n⦌

variable [T.PreservesHomology]

/-- The pullback comparison square on a refinement of the defining rigid stage. -/
theorem localCohomologyDiagramIso_baseChange (n : ℕ) :
    localCohomologyStagePull f j T (vertexSystem X T e) n ≫
      ((localCoefficientDiagram Y T (pull f.hom U) n).map
        (eqToHom (vertexSystem_baseChange f T e d η hη).symm)).app
          (op (Over.mk ((baseChange P f.hom).map j))) ≫
      (localCohomologyDiagramIso Y T (pullVertexFrame f T d) n).hom.app
        (op (Over.mk ((baseChange P f.hom).map j))) =
    (localCohomologyDiagramIso X T e n).hom.app (op (Over.mk j)) ≫
      HomologicalComplex.homologyMap ((ordinaryPullMap f V).pullSectionCochains η) n := by
  let a := (vertexSystem X T e).pullAlong (stagePull f V) (stagePull_naturality f j)
  let b := LocalSystem.changeMap ((LocalSystem.pullbackFunctor D
    ((diagram Y).map ((baseChange P f.hom).map j))).map
    (eqToHom (vertexSystem_baseChange f T e d η hη).symm))
  let Z := alternatingCofaceMapComplex D
  let H := HomologicalComplex.homologyFunctor Ab.{u + 1} (ComplexShape.up ℕ) n
  let K := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  have h := CommSq.mk (localCochainsIso_baseChange f j T e d η hη)
  have k := CommSq.mk ((liftHomologyIso T n).hom.naturality (Z.map (a ≫ b)))
  have w := (k.vert_comp (H.map_commSq h)).w
  have c := (Z ⋙ K ⋙ T).map_comp a b
  have v := (Category.assoc ((Z ⋙ K ⋙ T).map a) ((Z ⋙ K ⋙ T).map b)
    ((localCohomologyDiagramIso Y T (pullVertexFrame f T d) n).hom.app
      (op (Over.mk ((baseChange P f.hom).map j))))).symm
  exact v.trans ((congrArg (· ≫ _) c.symm).trans w)

end EtaleHomotopy.Comparison

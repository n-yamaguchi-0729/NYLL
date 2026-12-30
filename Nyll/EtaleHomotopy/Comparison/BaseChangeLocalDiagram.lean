/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeLocal
public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProComponents

/-!
# Pullback of continuous local cohomology of the étale type

A map of bases gives a map of over categories at the defining stage.
The maps on simplicial cohomology give a colimit map, which for small
coefficients agrees with pullback by the actual morphism of pro-spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe u

namespace EtaleHomotopy.Comparison

open HRR

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)
  {U V : HRR P X.obj}

/-- Pull a refinement back to a refinement of the inverse image stage. -/
abbrev rigidPullbackIndex (U : HRR P X.obj) : Over U ⥤ Over (pull f.hom U) :=
  Over.post (baseChange P f.hom)

private def overStagePull (j : V ⟶ U) :
    Over.mk ((diagram Y).map ((baseChange P f.hom).map j) ≫ stagePull f U) ⟶
      Over.mk ((diagram X).map j) :=
  Over.homMk (stagePull f V) (stagePull_naturality f j)

variable {D : Type*} [Category* D] [Abelian D] [HasProducts.{u} D]
  (T : D ⥤ Ab.{u + 1}) (L : LocalSystem ((diagram X).obj U) D) (n : ℕ)

private theorem localCoefficientDiagram_post {R S : Over (pull f.hom U)} (l : R ⟶ S) :
    ((localCoefficientDiagram Y T (pull f.hom U) n).obj (L.pullback (stagePull f U))).map l.op =
      ((LocalSystem.overCohomology _ _ n).obj L ⋙ T).map
        (((Over.post (diagram Y) ⋙ Over.map (stagePull f U)).map l).op) :=
  congrArg (alternatingCofaceMapComplex D ⋙
    HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n ⋙ T).map
      (L.pullAlong_pullback (stagePull f U) ((diagram Y).map l.left)
        (Over.w ((Over.post (diagram Y)).map l))
        (Over.w ((Over.post (diagram Y) ⋙ Over.map (stagePull f U)).map l)))

/-- Restriction of the local cohomology diagram to the inverse image stages. -/
def localCoefficientPullDiagram :
    (localCoefficientDiagram X T U n).obj L ⟶
      (rigidPullbackIndex f U).op ⋙
        (localCoefficientDiagram Y T (pull f.hom U) n).obj (L.pullback (stagePull f U)) where
  app R := localCohomologyStagePull f R.unop.hom T L n
  naturality R S a := by
    let H := (LocalSystem.overCohomology _ _ n).obj L ⋙ T
    let b := (Over.post (diagram X)).map a.unop
    let g := (Over.post (baseChange P f.hom)).map a.unop
    let c := (Over.post (diagram Y) ⋙ Over.map (stagePull f U)).map g
    have p : overStagePull f S.unop.hom ≫ b = c ≫ overStagePull f R.unop.hom :=
      Over.OverMorphism.ext (stagePull_naturality f a.unop.left)
    exact (H.map_comp b.op (overStagePull f S.unop.hom).op).symm.trans
      ((H.congr_map (congrArg Quiver.Hom.op p)).trans
        ((H.map_comp (overStagePull f R.unop.hom).op c.op).trans
          (congrArg (H.map (overStagePull f R.unop.hom).op ≫ ·)
            (localCoefficientDiagram_post f T L n g).symm)))

/-- Continuous pullback, allowing a coefficient universe change. -/
def localCohomologyPull :
    colimit ((localCoefficientDiagram X T U n).obj L) ⟶
      colimit ((localCoefficientDiagram Y T (pull f.hom U) n).obj (L.pullback (stagePull f U))) :=
  let j := (rigidPullbackIndex f U).op
  let K := (localCoefficientDiagram Y T (pull f.hom U) n).obj (L.pullback (stagePull f U))
  let a := colim.map (localCoefficientPullDiagram f (U := U) T L n)
  let b := colimit.pre K j
  a ≫ b

@[reassoc]
theorem ι_localCohomologyPull (j : V ⟶ U) :
    colimit.ι ((localCoefficientDiagram X T U n).obj L) (op (Over.mk j)) ≫
        localCohomologyPull f (U := U) T L n =
      localCohomologyStagePull f j T L n ≫
        colimit.ι ((localCoefficientDiagram Y T (pull f.hom U) n).obj
          (L.pullback (stagePull f U))) (op (Over.mk ((baseChange P f.hom).map j))) :=
  let J := (rigidPullbackIndex f U).op
  let K := (localCoefficientDiagram Y T (pull f.hom U) n).obj (L.pullback (stagePull f U))
  let h := colimit.ι_map_assoc (localCoefficientPullDiagram f (U := U) T L n)
    (op (Over.mk j)) (colimit.pre K J)
  h.trans (congrArg (localCohomologyStagePull f j T L n ≫ ·) (colimit.ι_pre K J (op (Over.mk j))))

/-- The colimit pullback computes the action of the pro-morphism on
continuous cohomology with small local coefficients. -/
theorem localCohomologyPull_eq (M : LocalSystem ((diagram X).obj U) Ab.{u}) :
    localCohomologyPull f (U := U) liftAb M n =
      @ProSSet.localCohomologyMap (etaleType Y) (etaleType X) (pull f.hom U) U n
        (etaleTypeMap f) M (stagePull f U) (etaleTypeMap_app f U).symm := by
  refine ProSSet.localCohomology_ext (etaleType X) U n M fun W j ↦ ?_
  let r : Over (pull f.hom U) := Over.mk ((baseChange P f.hom).map j)
  let s := Over.mk j
  let l : (Pro.Slice.overStage (etaleType Y) (stagePull f U)).diagram.obj r ⟶
      (Pro.Slice.overStage (etaleType X) (𝟙 ((diagram X).obj U))).diagram.obj s :=
    Over.homMk (stagePull f W) (by
      change stagePull f W ≫ (diagram X).map j ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact stagePull_naturality f j)
  have h := ((etaleType Y).post_id ((etaleTypeMap f).app U)).trans (etaleTypeMap_app f U)
  have e := @ProSSet.localCohomologyι_pullback ((diagram X).obj U) (etaleType Y) (etaleType X)
    (pull f.hom U) U (stagePull f U) (𝟙 _) n M (etaleTypeMap f)
    h r s l (etaleTypeMap_app f W).symm
  exact (ι_localCohomologyPull f liftAb M n j).trans e.symm

end EtaleHomotopy.Comparison

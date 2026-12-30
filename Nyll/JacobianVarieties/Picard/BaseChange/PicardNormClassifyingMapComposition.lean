/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.BaseChange.PicardNormClassifyingMapCurveChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.InvertibleNormPullbackPullbackIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleRigidifyPullbackTensorIso

/-! # Composition of classifying maps for Picard norms -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.NormChange

noncomputable section

open JacobianVarieties.Picard.Proofs.PullbackInverse.Sub2

namespace JacobianVarieties.Picard.Proofs.NormMapComposition

variable {R : Type u} [CommRing R] {C A T X : Scheme.{u}}
  {c : C ⟶ Spec (.of R)} {a : A ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)}
  {p : X ⟶ pullback a t} {d : ℕ}

/-- A change of representative by a base line contributes its d-th power before
normalization, hence contributes nothing to the rigidified output. -/
theorem stripNorm (D : Degree p d) (δ : SchemeHomOver (𝟙 _) a)
    (e : X ⟶ pullback a t) (w : e ≫ pullback.snd a t = p ≫ pullback.snd a t)
    {L M : (pullback a t).Modules} (inv : Scheme.Modules.IsInvertible L)
    (i : M ≅ Scheme.Modules.rigidify (rigSection a t δ) (pullback.snd a t) L) :
    Nonempty (Scheme.Modules.rigidify (rigSection a t δ) (pullback.snd a t)
      (Scheme.Modules.normModule p d ((Scheme.Modules.pullback e).obj M)) ≅
      (D.normalized δ (inv.pullback e)).L) := by
  have := D.finite
  have := D.flat
  have := D.fp
  let Q := rigCorrection δ t L
  let q := pullback.snd a t
  have line : Scheme.Modules.IsInvertible Q := (inv.pullback (rigSection a t δ)).dual.1
  have tensor := Scheme.Modules.nonempty_normModule_tensor_iso p d D.rank _ _
    (inv.pullback e) ((line.pullback q).pullback p)
  have power := Scheme.Modules.norm_of_presented_pullback p d D.rank q
    (M := Q) (line.pullback q) (Iso.refl _)
  refine RigidifiedLineBundle.normalizeBase δ (D.line (inv.pullback e)) (line.tensorPow d)
    ((Scheme.Modules.normModuleFunctor p d).mapIso ?_ ≪≫ tensor.some ≪≫
      whiskerLeftIso _ power.some)
  exact (Scheme.Modules.pullback e).mapIso i ≪≫
    Scheme.Modules.pullbackTensorObjIso e L ((Scheme.Modules.pullback q).obj Q) ≪≫
    whiskerLeftIso _ (Stacks.Cech.pullbackSquareIso q q p e w Q)

/-- Pulling a representative to another curve also preserves its class modulo base lines. -/
theorem stripPull (ε : SchemeHomOver (𝟙 _) c) (δ : SchemeHomOver (𝟙 _) a)
    (g : pullback a t ⟶ pullback c t) (w : g ≫ pullback.snd c t = pullback.snd a t)
    {L M : (pullback c t).Modules} (inv : Scheme.Modules.IsInvertible L)
    (i : M ≅ Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t) L) :
    Nonempty (Scheme.Modules.rigidify (rigSection a t δ) (pullback.snd a t)
      ((Scheme.Modules.pullback g).obj M) ≅
      (RigidifiedLineBundle.ofInvertible (ε := δ) _ (inv.pullback g)).L) := by
  let Q := rigCorrection ε t L
  have line : Scheme.Modules.IsInvertible Q := (inv.pullback (rigSection c t ε)).dual.1
  exact RigidifiedLineBundle.normalizeBase δ (inv.pullback g) line
    ((Scheme.Modules.pullback g).mapIso i ≪≫
      Scheme.Modules.pullbackTensorObjIso g L ((Scheme.Modules.pullback (pullback.snd c t)).obj Q)
      ≪≫ whiskerLeftIso _ ((Scheme.Modules.pullbackComp g _).app Q ≪≫
        (Scheme.Modules.pullbackCongr w).app Q))

/-- Change a commutative square of curves along the test scheme. -/
theorem testSquare {Y E : Scheme.{u}} {y : Y ⟶ Spec (.of R)} {z : E ⟶ Spec (.of R)}
    {f : Y ⟶ C} {g : E ⟶ Y} {j : A ⟶ C} {k : E ⟶ A}
    (hf : f ≫ c = y) (hg : g ≫ y = z) (hj : j ≫ c = a) (hk : k ≫ a = z)
    (w : g ≫ f = k ≫ j) (s : T ⟶ Spec (.of R)) :
    curveChange g hg s ≫ curveChange f hf s = curveChange k hk s ≫ curveChange j hj s := by
  have over : (k ≫ j) ≫ c = z := by rw [Category.assoc, hj, hk]
  exact (curveChange_comp f hf g hg _ over w s).trans (curveChange_comp j hj k hk _ over rfl s).symm

end JacobianVarieties.Picard.Proofs.NormMapComposition

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormMapComposition in
theorem exists_hom_classifies_normModule_pullback_and_schemeHomOverComp_eq_of_comp_eq
    {R : Type u} [CommRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of
      R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R)) (πα πβ : Y ⟶ C) (Hα : πα ≫ c = y) (Hβ : πβ ≫
      c = y)
    [IsFinite πα] [Flat πα] [LocallyOfFinitePresentation πα] (d : ℕ) (hd : ∀ x : C, πα.finrank x =
      d)
    (T : SchemeHomOver D.toBase D.toBase)
    (hT : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
      Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a T)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          (Scheme.Modules.normModule (curveChange (c' := y) πα Hα t) d
            ((Scheme.Modules.pullback (curveChange (c' := y) πβ Hβ t)).obj
              (h.poincare.pullbackAlong a).L))))
    {Ca : Scheme.{u}} (ca : Ca ⟶ Spec (CommRingCat.of R)) (εa : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) ca)
    (Da : RelativePic0Designation R ca) (ha : RepresentsRelSubPic ca εa (algEquivZeroCut ca εa) Da)
    (i : Ca ⟶ C) (hi : i ≫ c = ca)
    (ν : SchemeHomOver D.toBase Da.toBase)
    (hν : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
      Nonempty ((ha.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a ν)).L ≅
        Scheme.Modules.rigidify (rigSection ca t εa) (pullback.snd ca t)
          ((Scheme.Modules.pullback (curveChange i hi t)).obj (h.poincare.pullbackAlong a).L)))
    (e : pullback πα i ⟶ Ca) (he : e ≫ i = pullback.fst πα i ≫ πβ)
    (he' : e ≫ ca = pullback.snd πα i ≫ ca) :
    ∃ u : SchemeHomOver Da.toBase Da.toBase,
      (∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (b : SchemeHomOver t Da.toBase),
        Nonempty ((ha.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp b u)).L ≅
          Scheme.Modules.rigidify (rigSection ca t εa) (pullback.snd ca t)
            (Scheme.Modules.normModule
              (curveChange (c := ca) (c' := pullback.snd πα i ≫ ca) (pullback.snd πα i) rfl t) d
              ((Scheme.Modules.pullback
                  (curveChange (c := ca) (c' := pullback.snd πα i ≫ ca) e he' t)).obj
                (ha.poincare.pullbackAlong b).L)))) ∧
      (∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
        NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a T) ν =
          NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp a ν) u) := by
  have Dα : Degree πα d := ⟨inferInstance, inferInstance, inferInstance, hd⟩
  have sq : IsPullback (pullback.fst πα i) (pullback.snd πα i) πα i :=
    IsPullback.of_hasPullback πα i
  have Dp := Dα.change sq
  have := Dp.finite
  have := Dp.flat
  have := Dp.fp
  let z := pullback.snd πα i ≫ ca
  obtain ⟨u, act⟩ := exists_hom_classifies_rigidify_normModule_pullback_curveChange
    ca εa Da ha z (pullback.snd πα i) e rfl he' d Dp.rank
  refine ⟨u, act, ?_⟩
  intro S t x
  have top : pullback.fst πα i ≫ y = z := by
    unfold z
    rw [← Hα, ← Category.assoc, sq.w, Category.assoc, hi]
  let j := curveChange i hi t
  let k := curveChange (c := ca) (c' := z) (pullback.snd πα i) rfl t
  let b := curveChange e he' t
  have test := cartesian ca z t (pullback.snd πα i) rfl
  have grid : IsPullback (curveChange (pullback.fst πα i) top t) k (curveChange πα Hα t) j := by
    refine IsPullback.of_right ?_ (testSquare Hα top hi (show pullback.snd πα i ≫ ca = z from rfl)
      sq.w t) (cartesian c y t πα Hα)
    have outer := test.paste_horiz sq
    rw [(cartesian y z t (pullback.fst πα i) top).w, (cartesian c ca t i hi).w] at outer
    exact outer
  let L := h.poincare.pullbackAlong x
  have DA := Dα.change (cartesian c y t πα Hα)
  have inv := L.isInvertible.pullback (curveChange πβ Hβ t)
  have compare := DA.specialize grid inv
    (Stacks.Cech.pullbackSquareIso _ _ _ _ (testSquare Hβ top hi he' he.symm t) L.L)
  have first := stripPull ε εa j (curveChange_snd i hi t) (DA.line inv) (hT t x).some
  have w : b ≫ pullback.snd ca t = k ≫ pullback.snd ca t :=
    (curveChange_snd e he' t).trans (mapT_snd ca z t (pullback.snd πα i) rfl).symm
  have last := stripNorm (Dp.change test) εa b w (L.isInvertible.pullback j) (hν t x).some
  apply ha.ext_of_iso
  exact ⟨(hν t (postComp T x)).some ≪≫ first.some ≪≫
    Scheme.Modules.rigidifyMapIso (rigSection ca t εa) (pullback.snd ca t) compare.some ≪≫
    last.some.symm ≪≫ (act t (postComp ν x)).some.symm⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ
  PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η
  PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ_gS PresheafOfModules.pullback_oplaxMonoidal
open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
attribute [-instance]
  PresheafOfModules.pullback_monoidal' TwoChartCech.Sections.M0_moduleA
  TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
  TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module
  TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower
  TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing
  TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module
  TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup
  TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower
  CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup
  CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
  CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance]
  CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite
  CoherentBaseChange.TwoTermComplex.C1_free SheafOfModules.isIso_ihomModelToIhom
attribute [-simp]
  AlgebraicCurve.RelEffDivisor.mk.injEq
  AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec
  AlgebraicCurve.UnivDivisorPack.mk.injEq
  AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec
  AlgebraicGeometry.RelEffCartierDiv.mk.injEq
  AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec
  AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I
  AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor
  AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec
  AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition
  AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub
  AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
  AlgebraicGeometry.mapOnProdOver_fst
  AlgebraicGeometry.mapOnProdOver_fst_assoc
  AlgebraicGeometry.mapOnProdOver_id
  AlgebraicGeometry.mapOnProdOver_snd
  AlgebraicGeometry.mapOnProdOver_snd_assoc
  GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe
  GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left
  GoodReductionJacobian.relativeGroupLawOfGrpObj_inv
  GoodReductionJacobian.relativeGroupLawOfGrpObj_mul
  GoodReductionJacobian.relativeGroupLawOfGrpObj_one
  PresheafOfModules.freeεIso_hom_app
  PresheafOfModules.freeμIso_hom_app

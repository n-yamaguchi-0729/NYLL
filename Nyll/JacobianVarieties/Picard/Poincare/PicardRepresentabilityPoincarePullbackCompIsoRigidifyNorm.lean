/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.PresheafModulePushforward

public import Nyll.JacobianVarieties.Picard.Poincare.PullbackPoint
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange
public import Nyll.JacobianVarieties.Picard.BaseChange.IsPullbackBaseChangeSndCurveChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFinrankMorphismRestrictEqFinrank

/-! # Pullback compatibility of the rigidified Poincaré norm -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace AlgebraicGeometry.RelPicard.NormChange

variable {X Y Z W : Scheme.{u}} {a : Z ⟶ X} {b : W ⟶ Y} {p : X ⟶ Y} {q : Z ⟶ W}

/-- A cartesian square whose bottom edge lands in an open factors through
the restriction square, and the resulting square remains cartesian. -/
theorem throughOpen (sq : IsPullback a q p b) {U : Y.Opens} (g : W ⟶ U) (w : g ≫ U.ι = b) :
    ∃ j : Z ⟶ ↑(p ⁻¹ᵁ U), j ≫ (p ⁻¹ᵁ U).ι = a ∧ IsPullback j q (p ∣_ U) g := by
  let r := (isPullback_morphismRestrict p U).flip
  have eq : a ≫ p = (q ≫ g) ≫ U.ι := by rw [Category.assoc, w, sq.w]
  refine ⟨r.lift a (q ≫ g) eq, r.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (r.lift_snd _ _ _) r
  rw [r.lift_fst, w]
  exact sq

theorem degreeOverOpen (sq : IsPullback a q p b) {U : Y.Opens} {d : ℕ}
    (D : Degree (p ∣_ U) d) : Degree (q ∣_ (b ⁻¹ᵁ U)) d := by
  have outer := (isPullback_morphismRestrict q (b ⁻¹ᵁ U)).flip.paste_horiz sq
  obtain ⟨_, _, inner⟩ := throughOpen outer (U := U) (b ∣_ U) (morphismRestrict_ι b U)
  exact D.change inner

/-- A line presented as a norm over U can be evaluated along any map
factoring through U, with a prescribed model of the specialized source. -/
theorem specializeOpen (sq : IsPullback a q p b) (U : Y.Opens) (inside : Set.range b.base ⊆
  (U : Set Y))
    {d : ℕ} (D : Degree (p ∣_ U) d) {L : X.Modules} (inv : Scheme.Modules.IsInvertible L)
    {M : Y.Modules} (model : Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅
      Scheme.Modules.normModule (p ∣_ U) d ((Scheme.Modules.pullback (p ⁻¹ᵁ U).ι).obj L)))
    {N : Z.Modules} (line : (Scheme.Modules.pullback a).obj L ≅ N) :
    Nonempty ((Scheme.Modules.pullback b).obj M ≅ Scheme.Modules.normModule q d N) := by
  have range : Set.range b.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact inside
  let g := IsOpenImmersion.lift U.ι b range
  have w : g ≫ U.ι = b := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨j, hj, inner⟩ := throughOpen sq g w
  have comp := D.specialize inner (inv.pullback (p ⁻¹ᵁ U).ι)
    ((Scheme.Modules.pullbackComp j _).app L ≪≫ (Scheme.Modules.pullbackCongr hj).app L ≪≫ line)
  exact ⟨((Scheme.Modules.pullbackComp g U.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr w).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso model.some ≪≫ comp.some⟩

end AlgebraicGeometry.RelPicard.NormChange

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open NormChange

theorem nonempty_poincare_pullbackAlong_comp_iso_rigidify_normModule_of_range_subset
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P D)
    (πa πb : SchemeHomOver c' c) [IsFinite πa.val] [LocallyOfFinitePresentation πa.val]
    (U : C.Opens) (d : ℕ) (hfl : Flat (πa.val ∣_ U)) (hrk : ∀ y : C, y ∈ U → πa.val.finrank y = d)
    (𝒩 : (pullback c D.toBase).Modules) (h𝒩 : Scheme.Modules.IsInvertible 𝒩)
    (hNe : ∀ (V : (pullback c D.toBase).Opens) (d' : ℕ),
      Flat ((curveChange πa.val πa.property D.toBase) ∣_ V) →
        LocallyOfFinitePresentation ((curveChange πa.val
        πa.property D.toBase) ∣_ V) →
      (∀ y : V, ((curveChange πa.val πa.property D.toBase) ∣_ V).finrank y = d') →
      Nonempty ((Scheme.Modules.pullback V.ι).obj 𝒩 ≅
        Scheme.Modules.normModule ((curveChange πa.val πa.property D.toBase) ∣_ V) d'
          ((Scheme.Modules.pullback ((curveChange πa.val πa.property D.toBase) ⁻¹ᵁ V).ι).obj
            ((Scheme.Modules.pullback
              (curveChange πb.val πb.property D.toBase)).obj h.poincare.L))))
    (T : SchemeHomOver D.toBase D.toBase)
    (hT : Nonempty ((h.poincare.pullbackAlong T).L ≅
      Scheme.Modules.rigidify (rigSection c D.toBase ε) (pullback.snd c D.toBase) 𝒩))
    {T' : Scheme.{u}} (t : T' ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase)
    (hU : Set.range (pullback.fst c t).base ⊆ (U : Set C)) :
    Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a T)).L ≅
      Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
        (Scheme.Modules.normModule (curveChange πa.val πa.property t) d
          ((Scheme.Modules.pullback (curveChange πb.val πb.property t)).obj
            (h.poincare.pullbackAlong
            a).L))) := by
  have deg : Degree (πa.val ∣_ U) d := by
    have : Flat (πa.val ∣_ U) := hfl
    refine ⟨inferInstance, hfl, inferInstance, fun z => ?_⟩
    exact (Scheme.Hom.finrank_morphismRestrict_eq_finrank πa.val U z.val z.property).trans
      (hrk z.val z.property)
  let V := (pullback.fst c D.toBase) ⁻¹ᵁ U
  have family := degreeOverOpen (cartesian c c' D.toBase πa.val πa.property) deg
  have inside : Set.range (baseChangeSnd c a).base ⊆ (V : Set ↥(pullback c D.toBase)) := by
    rintro _ ⟨z, rfl⟩
    change (pullback.fst c D.toBase).base ((baseChangeSnd c a).base z) ∈ U
    rw [← Scheme.Hom.comp_apply, BaseChange.baseChangeSnd_fst']
    exact hU ⟨z, rfl⟩
  obtain ⟨comp⟩ := specializeOpen
    (isPullback_baseChangeSnd_curveChange πa.val πa.property a) V inside
    family (h.poincare.isInvertible.pullback (curveChange πb.val πb.property D.toBase))
    (hNe V d family.flat family.fp family.rank)
    (Stacks.Cech.pullbackSquareIso _ _ _ _
      (curveChange_baseChangeSnd πb.val πb.property a).symm h.poincare.L)
  exact ⟨(h.poincare.alongNormalized T a h𝒩 hT.some).some ≪≫
    Scheme.Modules.rigidifyMapIso (rigSection c t ε) (pullback.snd c t) comp⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-instance]
  AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback_monoidal
  AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization'
  AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
  AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal
  AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap
  AlgebraicGeometry.Scheme.Modules.sheafifyPullback_lifting
  PresheafOfModules.PullbackMonoidal.pullback_monoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ
  PresheafOfModules.pushforward_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_η
  PresheafOfModules.free_monoidal
  PresheafOfModules.restrictScalars_laxMonoidal
  PresheafOfModules.PullbackMonoidal.isIso_δ_gS
  PresheafOfModules.pullback_oplaxMonoidal
open _root_.PresheafOfModules.PullbackMonoidal in
attribute [-instance]
  instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb
attribute [-instance]
  PresheafOfModules.pullback_monoidal'
  AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField
  AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd
  AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst
  AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one
  AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field
  AlgebraicGeometry.IsProper.fiberToSpecResidueField
  TwoChartCech.Sections.M0_moduleA
  TwoChartCech.Sections.M1_module
  TwoChartCech.Cover.A01_algebra
  TwoChartCech.Cover.A0_algebra
  TwoChartCech.Cover.A1_commRing
  TwoChartCech.Cover.A1_algebra
  TwoChartCech.Sections.M01_module
  TwoChartCech.Sections.M0_addCommGroup
  TwoChartCech.Sections.M0_tower
  TwoChartCech.Sections.M01_addCommGroup
  TwoChartCech.Cover.A0_commRing
  TwoChartCech.Sections.M1_tower
  TwoChartCech.Sections.M01_moduleA
  TwoChartCech.Sections.M0_module
  TwoChartCech.Sections.M1_moduleA
  TwoChartCech.Sections.M1_addCommGroup
  TwoChartCech.Cover.A01_commRing
attribute [-instance]
  TwoChartCech.Sections.M01_tower
  CoherentBaseChange.TwoTermComplex.C0_module
  CoherentBaseChange.TwoTermComplex.C0_addCommGroup
  CoherentBaseChange.TwoTermComplex.C1_module
  CoherentBaseChange.TwoTermComplex.C1_addCommGroup
  CoherentBaseChange.TwoTermComplex.C0_free
  CoherentBaseChange.TwoTermComplex.C1_finite
  CoherentBaseChange.TwoTermComplex.C0_finite
  CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp]
  AlgebraicGeometry.RelPicard.rigSection_snd
  AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L
  AlgebraicGeometry.RelPicard.rigSection_snd_assoc
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
  AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec
  AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk
  AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe
  GoodReductionJacobian.relativeGroupLawOfGrpObj_inv
  GoodReductionJacobian.relativeGroupLawOfGrpObj_mul
  GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe
  GoodReductionJacobian.relativeGroupLawOfGrpObj_one
  GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left
  PresheafOfModules.freeεIso_hom_app
  PresheafOfModules.freeμIso_hom_app
  AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe
  AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe
  AlgebraicGeometry.RelPicard.BaseChange.restrict_P
  AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd
  AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst
  AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition
  PresheafOfModules.pushforwardCongr_inv_app_app_apply
  PresheafOfModules.pushforwardNatTrans_app_app_apply
  PresheafOfModules.pushforwardCongr_hom_app_app_apply
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0
  TwoChartCech.Sections.mk.injEq
  TwoChartCech.Cover.mk.injEq
  TwoChartCech.GrothendieckComplex.mk.injEq
  TwoChartCech.Sections.mk.sizeOf_spec
  TwoChartCech.Cover.mk.sizeOf_spec
  TwoChartCech.Cover.lineBundle_r0_apply
  TwoChartCech.GrothendieckComplex.mk.sizeOf_spec
  TwoChartCech.Cover.lineBundle_r1_apply
  CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
  CoherentBaseChange.TwoTermComplex.mk.injEq
  TwoChartCech.Mumford.dK_apply
  TwoChartCech.Mumford.ι0_apply
attribute [-simp]
  TwoChartCech.Mumford.ι1_apply
  TwoChartCech.KerCoprod.dK_apply
  TwoChartCech.KerCoprod.ι1_apply
  TwoChartCech.KerCoprod.ι0_apply
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right
  AlgebraicGeometry.Scheme.Modules.map_unitSection
  AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply
  AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left
  AlgebraicGeometry.Scheme.Modules.tensorPow_zero
  AlgebraicGeometry.Scheme.Modules.tensorPow_succ

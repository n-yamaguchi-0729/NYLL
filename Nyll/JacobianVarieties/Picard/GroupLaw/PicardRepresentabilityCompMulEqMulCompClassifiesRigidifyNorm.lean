/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.PresheafModulePushforward

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityCompMulEqMulCompTransform
public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.FibrewiseAlgebraicEquivalenceOfInvertibleNormCurveChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.NormTensorIso
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint

/-! # Rigidified norms and multiplication on the relative Picard scheme -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.NormChange

noncomputable section

namespace AlgebraicGeometry.RelPicard.NormChange

variable {R : Type u} [CommRing R] {C C' T X : Scheme.{u}}
  {c : C ⟶ Spec (.of R)} {c' : C' ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)}
  {p : X ⟶ pullback c t} {d : ℕ}

theorem degreeOnTest (π : C' ⟶ C) (hπ : π ≫ c = c')
    [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (n : ℕ) (rank : ∀ y : C, π.finrank y = n) (s : T ⟶ Spec (.of R)) :
    Degree (curveChange π hπ s) n :=
  Degree.change (π := π) ⟨inferInstance, inferInstance, inferInstance, rank⟩
    (cartesian c c' s π hπ)

variable (D : Degree p d) (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)
  {L M N : X.Modules}

/-- Normalize any norm landing on the product with the test scheme. -/
def Degree.normalized (hL : Scheme.Modules.IsInvertible L) : RigidifiedLineBundle c ε t :=
  RigidifiedLineBundle.ofInvertible _ (D.line hL)

theorem Degree.normalizedUnit (hL : Scheme.Modules.IsInvertible L) (i : L ≅ 𝟙_ X.Modules) :
    Nonempty ((D.normalized ε hL).L ≅ (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L) := by
  let U := RigidifiedLineBundle.unit (c := c) (ε := ε) t
  exact ⟨Scheme.Modules.rigidifyMapIso (rigSection c t ε) (pullback.snd c t)
      ((Scheme.Modules.normModuleFunctor p d).mapIso i ≪≫ D.unit.some)
    ≪≫ (RigidifiedLineBundle.nonempty_ofInvertible_iso_of_rigidified U).some⟩

theorem Degree.normalizedTensor (hL : Scheme.Modules.IsInvertible L)
    (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N)
    (i : N ≅ L ⊗ M) :
    Nonempty ((D.normalized ε hN).L ≅ ((D.normalized ε hL).tensor (D.normalized ε hM)).L) := by
  have := D.finite
  have := D.flat
  have := D.fp
  obtain ⟨q⟩ := Scheme.Modules.nonempty_normModule_tensor_iso p d D.rank L M hL hM
  exact ⟨Scheme.Modules.rigidifyMapIso (rigSection c t ε) (pullback.snd c t)
      ((Scheme.Modules.normModuleFunctor p d).mapIso i ≪≫ q)
    ≪≫ (RigidifiedLineBundle.nonempty_ofInvertible_tensor_iso (ε := ε) (D.line hL)
      (D.line hM)).some⟩

end AlgebraicGeometry.RelPicard.NormChange

theorem _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.pointwiseMulAndZero
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicGroupCondition c ε} {P' : SubPicGroupCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    (h' : RepresentsRelSubPic c' ε' P'.toSubPicCondition D')
    (Φ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c' ε' t → RigidifiedLineBundle c ε t)
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t),
      P'.P t M → P.P t (Φ t M))
    (htensor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (M M' : RigidifiedLineBundle c' ε' t),
      Nonempty ((Φ t (M.tensor M')).L ≅ ((Φ t M).tensor (Φ t M')).L))
    (hunit : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      Nonempty ((Φ t (RigidifiedLineBundle.unit t)).L ≅
        (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L))
    (φ : SchemeHomOver D'.toBase D.toBase)
    (congr : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (M N : RigidifiedLineBundle c' ε' t),
      Nonempty (M.L ≅ N.L) → Nonempty ((Φ t M).L ≅ (Φ t N).L))
    (point : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t D'.toBase),
      Nonempty ((h.poincare.pullbackAlong (postComp φ x)).L ≅
        (Φ t (h'.poincare.pullbackAlong x)).L)) :
    (∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D'.toBase),
      NeronModelInfra.schemeHomOverComp (h'.relativeGroupLaw.mul s x y) φ =
        h.relativeGroupLaw.mul s (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) ∧
    D'.zeroSection ≫ φ.val = D.zeroSection := by
  apply RepresentsRelSubPic.comp_mul_eq_mul_comp_of_transform
    (P := P) (P' := P') h h' Φ hcut htensor hunit φ
  intro T t M m
  apply h.classify_unique
  let x := h'.classify t M m
  exact ⟨(point t x).some ≪≫
    (congr t (h'.poincare.pullbackAlong x) M (h'.classify_spec t M m)).some⟩

namespace JacobianVarieties.Picard.Proofs.NormMultiplication.P2mNormHomCrux

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
  (π : C' ⟶ C) (hπ : π ≫ c = c')
  [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
  (d : ℕ) (hd : ∀ y : C, π.finrank y = d)

include hd

theorem hinv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t) :
    Scheme.Modules.IsInvertible (Scheme.Modules.normModule (curveChange π hπ t) d M.L) :=
  (degreeOnTest π hπ d hd t).line M.isInvertible

/-- The norm of a line bundle, normalized along the target section. -/
def Phi {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t) :
    RigidifiedLineBundle c ε t :=
  (degreeOnTest π hπ d hd t).normalized ε M.isInvertible

theorem Phi_L {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
    :
    (Phi (ε := ε) π hπ d hd t M).L =
      (RigidifiedLineBundle.ofInvertible (ε := ε)
        (Scheme.Modules.normModule (curveChange π hπ t) d M.L) (hinv π hπ d hd t M)).L := rfl

theorem hcongr {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c' ε' t)
    (h : Nonempty (M.L ≅ M'.L)) :
    Nonempty ((Phi (ε := ε) π hπ d hd t M).L ≅ (Phi (ε := ε) π hπ d hd t M').L) :=
  ⟨Scheme.Modules.rigidifyMapIso (rigSection c t ε) (pullback.snd c t)
    ((Scheme.Modules.normModuleFunctor (curveChange π hπ t) d).mapIso h.some)⟩

theorem hcut {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (Phi (ε := ε) π hπ d hd t M) := by
  refine FibrewiseAlgEquivZero.ofInvertible_normModule_curveChange (ε := ε) π hπ d hd M.L
    M.isInvertible ?_ (hinv π hπ d hd t M)
  exact hM

theorem hunit {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Nonempty ((Phi (ε := ε) π hπ d hd t (RigidifiedLineBundle.unit (c := c') (ε := ε') t)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L) :=
  (degreeOnTest π hπ d hd t).normalizedUnit ε
    (RigidifiedLineBundle.unit (c := c') (ε := ε') t).isInvertible (Iso.refl _)

theorem htensor {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c' ε' t) :
    Nonempty ((Phi (ε := ε) π hπ d hd t (M.tensor M')).L ≅
      ((Phi (ε := ε) π hπ d hd t M).tensor (Phi (ε := ε) π hπ d hd t M')).L) :=
  (degreeOnTest π hπ d hd t).normalizedTensor ε M.isInvertible M'.isInvertible
    (M.tensor M').isInvertible (Iso.refl _)

end JacobianVarieties.Picard.Proofs.NormMultiplication.P2mNormHomCrux

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormMultiplication.P2mNormHomCrux in
theorem comp_mul_eq_mul_comp_of_classifies_rigidify_normModule
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) c'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (h' : RepresentsRelSubPic c' ε'
      (algEquivZeroCut c' ε') D')
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ x : C, π.finrank x = d)
    (N : SchemeHomOver D'.toBase D.toBase)
    (hN : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D'.toBase),
      Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a N)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          (Scheme.Modules.normModule (curveChange π hπ t) d (h'.poincare.pullbackAlong a).L))) :
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t D'.toBase),
        NeronModelInfra.schemeHomOverComp
            ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').mul t x y)
              N =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t
            (NeronModelInfra.schemeHomOverComp x N) (NeronModelInfra.schemeHomOverComp y N)) ∧
      D'.zeroSection ≫ N.val = D.zeroSection :=
  h.pointwiseMulAndZero (P := algEquivZeroGroupCut c ε) (P' := algEquivZeroGroupCut c' ε') h'
    (Phi (ε := ε) π hπ d hd) (hcut (ε := ε) π hπ d hd) (htensor (ε := ε) π hπ d hd)
    (hunit (ε := ε) (ε' := ε') π hπ d hd) N (hcongr (ε := ε) π hπ d hd) hN

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-simp]
  AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L
  AlgebraicGeometry.RelPicard.rigSection_snd
  AlgebraicGeometry.RelPicard.rigSection_snd_assoc
  AlgebraicGeometry.Scheme.Modules.familyOfHom_app
  AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left
  AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right
  AlgebraicGeometry.Scheme.Modules.map_unitSection
  AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection
  AlgebraicGeometry.Scheme.Modules.pullbackUnitHom_def
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply
  AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply
  AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
  AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
  AlgebraicGeometry.Scheme.Modules.tensorPow_succ
  AlgebraicGeometry.Scheme.Modules.tensorPow_zero
  AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left
  AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right
  AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0
  AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1
  CoherentBaseChange.TwoTermComplex.mk.injEq
  CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
  PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom
  PresheafOfModules.pushforwardCongr_hom_app_app_apply
  PresheafOfModules.pushforwardCongr_inv_app_app_apply
  PresheafOfModules.pushforwardNatTrans_app_app_apply
  SheafOfModules.ihomEval_unit_app
  SheafOfModules.ihomSectionsEquivFamily_unit
  SheafOfModules.unit_ihomSectionsEquivFamily
  TwoChartCech.Cover.lineBundle_r0_apply
  TwoChartCech.Cover.lineBundle_r1_apply
  TwoChartCech.Cover.mk.injEq
  TwoChartCech.Cover.mk.sizeOf_spec
  TwoChartCech.GrothendieckComplex.mk.injEq
  TwoChartCech.GrothendieckComplex.mk.sizeOf_spec
  TwoChartCech.KerCoprod.dK_apply
  TwoChartCech.KerCoprod.ι0_apply
  TwoChartCech.KerCoprod.ι1_apply
  TwoChartCech.Mumford.dK_apply
  TwoChartCech.Mumford.ι0_apply
  TwoChartCech.Mumford.ι1_apply
  TwoChartCech.Sections.mk.injEq
  TwoChartCech.Sections.mk.sizeOf_spec

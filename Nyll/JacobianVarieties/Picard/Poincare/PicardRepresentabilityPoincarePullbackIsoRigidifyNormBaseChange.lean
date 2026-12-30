/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Rigidification.PoincareRigidifiedNormBaseChange
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDivRestrict
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SerrePairingInt
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints

/-! # Base change of the normalized rigidified Poincaré bundle -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.RelPicard.NormChange
open AlgebraicGeometry.SmoothProperCurve

namespace JacobianVarieties.Picard.Proofs.NormPoincareBaseChange.T2Sol

export JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC
  (pullbackRigidifyIso fstPoint fstPoint_coe)

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC (projectCurve poincareOfRIso)

section MonoBase

variable (R : Type u) [CommRing R] (K : Type u) [CommRing K] [Algebra R K] [Mono (specMap R K)]
  {Y T : Scheme.{u}} (y : Y ⟶ Spec (.of K)) (t : T ⟶ Spec (.of K))

theorem isPullback_of_mono :
    IsPullback (pullback.fst y t) (pullback.snd y t) (y ≫ specMap R K) (t ≫ specMap R K) :=
  RelEffCartierDiv.isPullback_of_comp_mono y t (specMap R K) rfl rfl

/-- Comparison of the two fibre products under change of base. -/
noncomputable def eY : Limits.pullback y t ≅ Limits.pullback (y ≫ specMap R K) (t ≫ specMap R K) :=
  (isPullback_of_mono R K y t).isoPullback

theorem eY_hom_fst :
    (eY R K y t).hom ≫ pullback.fst (y ≫ specMap R K) (t ≫ specMap R K) = pullback.fst y t :=
  (isPullback_of_mono R K y t).isoPullback_hom_fst

theorem eY_hom_snd :
    (eY R K y t).hom ≫ pullback.snd (y ≫ specMap R K) (t ≫ specMap R K) = pullback.snd y t :=
  (isPullback_of_mono R K y t).isoPullback_hom_snd

end MonoBase

section Squares

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (K : Type u) [CommRing
  K] [Algebra R K]
  [Mono (specMap R K)] {Y T : Scheme.{u}} (y : Y ⟶ Spec (.of K)) (t : T ⟶ Spec (.of K))
  (π : Y ⟶ C) (Hπ : π ≫ c = y ≫ specMap R K) (Hπ₁ : pullback.lift π y Hπ ≫
    SmoothProperCurve.baseChange R c K = y)

theorem eY_curveChange :
    (eY R K y t).hom ≫ curveChange (c' := y ≫ specMap R K) π Hπ (t ≫ specMap R K) =
      curveChange (c' := y) (pullback.lift π y Hπ) Hπ₁ t ≫ (BaseChange.κ c K t).hom :=
  projectCurve c K t (𝟙 Y) (eY R K y t).hom
    ((eY_hom_fst R K y t).trans (Category.comp_id _).symm) (eY_hom_snd R K y t)
    π Hπ (pullback.lift π y Hπ) Hπ₁ ((pullback.lift_fst _ _ _).trans (Category.id_comp π).symm)

theorem eY_inv_curveChange :
    (eY R K y t).inv ≫ curveChange (c' := y) (pullback.lift π y Hπ) Hπ₁ t =
      curveChange (c' := y ≫ specMap R K) π Hπ (t ≫ specMap R K) ≫ (BaseChange.κ c K t).inv := by
  apply (cancel_mono (BaseChange.κ c K t).hom).mp
  rw [Category.assoc, ← eY_curveChange, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

theorem isPullback_curveChange :
    IsPullback (eY R K y t).inv (curveChange (c' := y ≫ specMap R K) π Hπ (t ≫ specMap R K))
      (curveChange (c' := y) (pullback.lift π y Hπ) Hπ₁ t) (BaseChange.κ c K t).inv :=
  IsPullback.of_horiz_isIso ⟨eY_inv_curveChange c K y t π Hπ Hπ₁⟩

end Squares

section Classify

open AlgebraicGeometry.RelPicard.BaseTransport

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙
  (Spec (.of R))) c)
  (K : Type u) [CommRing K] [Algebra R K]
  (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (h' : RepresentsRelSubPic (SmoothProperCurve.baseChange R c K)
    (SmoothProperCurve.sectionBaseChange K ε)
    (algEquivZeroCut (SmoothProperCurve.baseChange R c K) (SmoothProperCurve.sectionBaseChange K
      ε)) (D.baseChange K))
  (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε K
    (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R K), pullback.condition⟩)).L))
  {T : Scheme.{u}} (t : T ⟶ Spec (.of K))

/-- Comparison of the first projections for the Poincaré bundle. -/
noncomputable def poincareFstIso (b : SchemeHomOver t (D.baseChange K).toBase) :
    (h.poincare.pullbackAlong (fstPoint c K D t b)).L ≅ (BaseChange.toR c ε K
      (h'.poincare.pullbackAlong b)).L :=
  (BaseChange.toR_ofR_iso c ε K (h.poincare.pullbackAlong (fstPoint c K D t b))).symm ≪≫
    (Scheme.Modules.pullback (BaseChange.κ c K t).inv).mapIso
      (poincareOfRIso c ε K D h h' hP t b).symm

theorem toR_mem
    (M : RigidifiedLineBundle (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε) t)
    (hM : (algEquivZeroCut (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε)).P t M) :
    (algEquivZeroCut c ε).P (t ≫ specMap R K) (BaseChange.toR c ε K M) :=
  (BaseChange.fibrewiseAlgEquivZero_toR_iff c ε K M).mpr hM

include hP in
theorem fstPoint_classify
    (M : RigidifiedLineBundle (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε) t)
    (hM : (algEquivZeroCut (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε)).P t M) :
    fstPoint c K D t (h'.classify t M hM) = h.classify (t ≫ specMap R K) (BaseChange.toR c ε K M)
      (toR_mem c ε K t M hM) := by
  apply h.classify_unique
  exact ⟨poincareFstIso c ε K D h h' hP t _ ≪≫
    (Scheme.Modules.pullback (BaseChange.κ c K t).inv).mapIso (h'.classify_spec t M hM).some⟩

end Classify

end JacobianVarieties.Picard.Proofs.NormPoincareBaseChange.T2Sol

namespace AlgebraicGeometry.RelPicard

open JacobianVarieties.Picard.Proofs.NormPoincareBaseChange.T2Sol
open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC (transportNorm projectAction)

theorem RepresentsRelSubPic.nonempty_poincare_pullbackAlong_iso_rigidify_normModule_baseChange
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c)
    (K : Type u) [CommRing K] [Algebra R K] [Mono (specMap R K)]
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε)
      (algEquivZeroCut (SmoothProperCurve.baseChange R c K) (SmoothProperCurve.sectionBaseChange K
        ε)) (D.baseChange K))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε K
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R K), pullback.condition⟩)).L))
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K))
    (πα πβ : Y ⟶ C) (Hα : πα ≫ c = y ≫ specMap R K) (Hβ : πβ ≫ c = y ≫ specMap R K)
    [IsFinite (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K))]
    [Flat (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K))]
    [LocallyOfFinitePresentation (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K))]
    (d : ℕ) (hd : ∀ z, (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K)).finrank z = d)
    (φ₁ : SchemeHomOver D.toBase D.toBase)
    (hmoduli :
      ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (.of K))
          (M : RigidifiedLineBundle c ε (t' ≫ specMap R K))
          (hM : (algEquivZeroCut c ε).P (t' ≫ specMap R K) M),
        Nonempty ((h.poincare.pullbackAlong
            (NeronModelInfra.schemeHomOverComp (h.classify (t' ≫ specMap R K) M hM) φ₁)).L ≅
          Scheme.Modules.rigidify (rigSection c (t' ≫ specMap R K) ε) (pullback.snd c (t' ≫ specMap
            R K))
            (Scheme.Modules.normModule (curveChange (c' := y ≫ specMap R K) πα Hα (t' ≫ specMap R
              K)) d
              ((Scheme.Modules.pullback (curveChange (c' := y ≫ specMap R K) πβ Hβ (t' ≫ specMap R
                K))).obj M.L))))
    (φ₁K : SchemeHomOver (D.baseChange K).toBase (D.baseChange K).toBase)
    (hφ₁K : φ₁K.val ≫ pullback.fst D.toBase (specMap R K) = pullback.fst D.toBase (specMap R K) ≫
      φ₁.val)
    (Hα₁ : pullback.lift πα y Hα ≫ SmoothProperCurve.baseChange R c K = y)
    (Hβ₁ : pullback.lift πβ y Hβ ≫ SmoothProperCurve.baseChange R c K = y)
    (T : Scheme.{u}) (t : T ⟶ Spec (.of K))
    (M : RigidifiedLineBundle (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε) t)
    (hM : (algEquivZeroCut (SmoothProperCurve.baseChange R c K)
      (SmoothProperCurve.sectionBaseChange K ε)).P t M) :
    Nonempty ((h'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp (h'.classify t M hM)
      φ₁K)).L ≅
      Scheme.Modules.rigidify
        (rigSection (SmoothProperCurve.baseChange R c K) t (SmoothProperCurve.sectionBaseChange K
          ε))
        (pullback.snd (SmoothProperCurve.baseChange R c K) t)
        (Scheme.Modules.normModule (curveChange (c' := y) (pullback.lift πα y Hα) Hα₁ t) d
          ((Scheme.Modules.pullback (curveChange (c' := y) (pullback.lift πβ y Hβ) Hβ₁ t)).obj
            M.L))) := by
  let b := h'.classify t M hM
  let L := BaseChange.toR c ε K M
  have m := toR_mem c ε K t M hM
  have eq := (projectAction c K D t φ₁ φ₁K hφ₁K b).trans
    (congrArg (postComp φ₁) (fstPoint_classify c ε K D h h' hP t M hM))
  have deg : Degree (pullback.lift πα y Hα) d :=
    ⟨inferInstance, inferInstance, inferInstance, hd⟩
  have test : Degree (curveChange (pullback.lift πα y Hα) Hα₁ t) d :=
    deg.change (cartesian (SmoothProperCurve.baseChange R c K) y t _ Hα₁)
  have original := test.change (isPullback_curveChange c K y t πα Hα Hα₁)
  let β := curveChange πβ Hβ (t ≫ specMap R K)
  let β' := curveChange (pullback.lift πβ y Hβ) Hβ₁ t
  have source := Stacks.Cech.pullbackSquareIso _ _ _ _
    (eY_curveChange c K y t πβ Hβ Hβ₁) L.L ≪≫
      (Scheme.Modules.pullback β').mapIso (BaseChange.ofR_toR_iso c ε K M)
  exact transportNorm c ε K D h h' hP t original
    (IsPullback.of_horiz_isIso ⟨eY_curveChange c K y t πα Hα Hα₁⟩)
    (L.isInvertible.pullback β) source (postComp φ₁K b) eq (hmoduli T t L m)

end AlgebraicGeometry.RelPicard

attribute [-simp]
  AlgebraicGeometry.RelPicard.RigKerDualNumber.baseTransport_mk
  AlgebraicGeometry.RelPicard.BaseTransport.idOver_coe
  AlgebraicGeometry.RelPicard.RigKerDualNumber.baseTransport_symm_mk
  PresheafOfModules.pushforwardCongr_inv_app_app_apply
  PresheafOfModules.pushforwardNatTrans_app_app_apply
  PresheafOfModules.pushforwardCongr_hom_app_app_apply
  TwoChartCech.Mumford.dK_apply
  TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply
  TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply

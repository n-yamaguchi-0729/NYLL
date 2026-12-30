/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackIsoRigidifyNormBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.ChangeRigidification
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.JacobianVarieties.Picard.Representability.InversePairSections
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf

/-!
# Base change of the comparison between rigidifying sections

The dual corrections identify changing the section before and after scalar
extension. The actual Poincare families then identify the comparison morphisms.
All base rings are arbitrary commutative rings, including nonreduced tensor products.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open AlgebraicGeometry.RelPicard.BaseChange NeronModelInfra GoodReductionJacobian
open JacobianVarieties.Picard.Proofs.InversePairSections.Sub2c

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC (pullbackRigidifyIso)
open JacobianVarieties.Picard.Proofs.NormPoincareBaseChange.T2Sol (fstPoint_classify)

namespace JacobianVarieties.Picard.SectionComparison

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)}

/-- Changing the rigidifying section commutes with restriction along the actual
iterated-pullback isomorphism. -/
noncomputable def toR_twistIso
    (ε₁ ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (R' : Type u) [CommRing R'] [Algebra R R']
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R')}
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε₁) t) :
    (toR c ε₂ R' (ChangeRigidification.twist
      (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) M)).L ≅
      (ChangeRigidification.twist ε₁ ε₂ (toR c ε₁ R' M)).L := by
  have snd : (κ c R' t).inv ≫ pullback.snd (baseChange R c R') t =
      pullback.snd c (t ≫ specMap R R') := by
    rw [← κ_hom_snd c R' t, Iso.inv_hom_id_assoc]
  exact (Scheme.Modules.pullback (κ c R' t).inv).mapIso
      (RigidifiedLineBundle.twistNormalized (sectionBaseChange R' ε₂) M).some ≪≫
    pullbackRigidifyIso _ _ _ _ _ (rigSection_κ_inv c ε₂ R' t) snd M.L ≪≫
    (RigidifiedLineBundle.twistNormalized ε₂ (toR c ε₁ R' M)).some.symm

private theorem classify_baseChange_fst
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hP : Nonempty (h'.poincare.L ≅ (ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t)
    (hM : FibrewiseAlgEquivZero M) :
    (h'.classify t M hM).val ≫ pullback.fst D.toBase (specMap R R') =
      (h.classify (t ≫ specMap R R') (toR c ε R' M)
        ((fibrewiseAlgEquivZero_toR_iff c ε R' M).2 hM)).val :=
  congrArg Subtype.val (fstPoint_classify c ε R' D h h' hP t M hM)

/-- The comparison obtained by changing sections commutes with scalar extension.
The extended representations and their Poincare comparisons come from the proved
base-change construction, rather than additional compatibility assumptions. -/
theorem sectionComparison_baseChange
    (ε₁ ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D₁ D₂ : RelativePic0Designation R c}
    (h₁ : RepresentsRelSubPic c ε₁ (algEquivZeroCut c ε₁) D₁)
    (h₂ : RepresentsRelSubPic c ε₂ (algEquivZeroCut c ε₂) D₂)
    (R' : Type u) [CommRing R'] [Algebra R R'] :
    let h₁' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε₁)
        (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε₁)) (D₁.baseChange R') :=
      (exists_representsRelSubPic_baseChange R c ε₁ D₁ h₁ R').choose
    let h₂' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε₂)
        (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε₂)) (D₂.baseChange R') :=
      (exists_representsRelSubPic_baseChange R c ε₂ D₂ h₂ R').choose
    let θ : SchemeHomOver D₁.toBase D₂.toBase := (exists_theta ε₁ ε₂ h₁ h₂).choose
    let θ' : SchemeHomOver (D₁.baseChange R').toBase (D₂.baseChange R').toBase :=
      (exists_theta (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) h₁' h₂').choose
    θ'.val ≫ pullback.fst D₂.toBase (specMap R R') =
      pullback.fst D₁.toBase (specMap R R') ≫ θ.val := by
  intro h₁' h₂' θ θ'
  have hP₁ := (exists_representsRelSubPic_baseChange R c ε₁ D₁ h₁ R').choose_spec
  have hP₂ := (exists_representsRelSubPic_baseChange R c ε₂ D₂ h₂ R').choose_spec
  let t : (D₁.baseChange R').P ⟶ Spec (CommRingCat.of R') := (D₁.baseChange R').toBase
  let M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε₁) t := h₁'.poincare
  have hM : FibrewiseAlgEquivZero M := h₁'.poincare_mem
  have hid : h₁'.classify t M hM = ⟨𝟙 (D₁.baseChange R').P, Category.id_comp t⟩ :=
    (h₁'.classify_unique t M hM _
      ⟨(Scheme.Modules.pullbackCongr (baseChangeSnd_id (baseChange R c R') t)).app M.L ≪≫
        (Scheme.Modules.pullbackId (pullback (baseChange R c R') t)).app M.L⟩).symm
  have hθ' : postComp θ' (h₁'.classify t M hM) = h₂'.classify t
      (ChangeRigidification.twist
        (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) M)
      (ChangeRigidification.twist_cut
        (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) t M hM) :=
    (exists_theta (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) h₁' h₂').choose_spec t M hM
  rw [hid] at hθ'
  have hθ'val : θ'.val = (h₂'.classify t
      (ChangeRigidification.twist
        (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) M)
      (ChangeRigidification.twist_cut
        (sectionBaseChange R' ε₁) (sectionBaseChange R' ε₂) t M hM)).val := by
    simpa only [postComp, Category.id_comp] using congrArg Subtype.val hθ'
  have hfst := classify_baseChange_fst ε₁ D₁ h₁ R' h₁' hP₁ t M hM
  erw [hid, Category.id_comp] at hfst
  rw [hθ'val, classify_baseChange_fst ε₂ D₂ h₂ R' h₂' hP₂, hfst]
  have hθ : postComp θ (h₁.classify (t ≫ specMap R R') (toR c ε₁ R' M)
      ((fibrewiseAlgEquivZero_toR_iff c ε₁ R' M).2 hM)) =
      h₂.classify (t ≫ specMap R R')
        (ChangeRigidification.twist ε₁ ε₂ (toR c ε₁ R' M))
        (ChangeRigidification.twist_cut ε₁ ε₂ (t ≫ specMap R R') (toR c ε₁ R' M)
          ((fibrewiseAlgEquivZero_toR_iff c ε₁ R' M).2 hM)) :=
    (exists_theta ε₁ ε₂ h₁ h₂).choose_spec (t ≫ specMap R R')
      (toR c ε₁ R' M) ((fibrewiseAlgEquivZero_toR_iff c ε₁ R' M).2 hM)
  refine (congrArg Subtype.val (h₂.classifyOfIso (t ≫ specMap R R') _ _ _
    (ChangeRigidification.twist_cut ε₁ ε₂ (t ≫ specMap R R') (toR c ε₁ R' M)
      ((fibrewiseAlgEquivZero_toR_iff c ε₁ R' M).2 hM))
    ⟨toR_twistIso ε₁ ε₂ R' M⟩)).trans ?_
  exact (congrArg Subtype.val hθ).symm

end JacobianVarieties.Picard.SectionComparison

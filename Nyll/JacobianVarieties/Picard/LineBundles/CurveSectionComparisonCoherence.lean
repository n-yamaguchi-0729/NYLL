/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.ChangeRigidification
public import Nyll.JacobianVarieties.Picard.Representability.InversePairIso
public import Nyll.SchemeTheory.CategoryTheory.TensorInverseIso
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedLineBundleTwistCoherence
public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityPostCompEqPostComp

/-! # Coherence of the comparison maps for sections of curves -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.RelPicard.ChangeRigidification

open JacobianVarieties.Picard.Proofs.InversePairIsoSections
open JacobianVarieties.Picard.Proofs.PullbackInverse.Sub2 (curveChange_comp)
open RigidifiedLineBundle

namespace JacobianVarieties.Picard.CurveSectionComparison

variable {R : Type u} [CommRing R] {C₁ C₂ C₃ : Scheme.{u}}
  {c₁ : C₁ ⟶ Spec (.of R)} {c₂ : C₂ ⟶ Spec (.of R)} {c₃ : C₃ ⟶ Spec (.of R)}

theorem transport_comp
    (ε₁ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c₂)
    (ε₃ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c₃)
    (e₁₂ : C₁ ≅ C₂) (e₂₃ : C₂ ≅ C₃)
    (h₁₂ : e₁₂.hom ≫ c₂ = c₁) (h₁₂' : e₁₂.inv ≫ c₁ = c₂)
    (h₂₃ : e₂₃.hom ≫ c₃ = c₂) (h₂₃' : e₂₃.inv ≫ c₂ = c₃)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle c₁ ε₁ t) :
    let h₁₃ : (e₁₂ ≪≫ e₂₃).hom ≫ c₃ = c₁ :=
      (Category.assoc _ _ _).trans ((congrArg (e₁₂.hom ≫ ·) h₂₃).trans h₁₂)
    let h₁₃' : (e₁₂ ≪≫ e₂₃).inv ≫ c₁ = c₃ :=
      (Category.assoc _ _ _).trans ((congrArg (e₂₃.inv ≫ ·) h₁₂').trans h₂₃')
    Nonempty ((I2.Phi ε₂ ε₃ e₂₃.inv e₂₃.hom h₂₃' h₂₃ e₂₃.hom_inv_id t
      (I2.Phi ε₁ ε₂ e₁₂.inv e₁₂.hom h₁₂' h₁₂ e₁₂.hom_inv_id t M)).L ≅
      (I2.Phi ε₁ ε₃ (e₁₂ ≪≫ e₂₃).inv (e₁₂ ≪≫ e₂₃).hom h₁₃' h₁₃
        (e₁₂ ≪≫ e₂₃).hom_inv_id t M).L) := by
  intro h h'
  let N := I2.Phi ε₁ ε₂ e₁₂.inv e₁₂.hom h₁₂' h₁₂ e₁₂.hom_inv_id t M
  let p := curveChange e₁₂.inv h₁₂' t
  let q := curveChange e₂₃.inv h₂₃' t
  let r := curveChange (e₁₂ ≪≫ e₂₃).inv h' t
  obtain ⟨i⟩ := I2.normalized ε₁ ε₂ e₁₂.inv e₁₂.hom h₁₂' h₁₂ e₁₂.hom_inv_id t M
  obtain ⟨j⟩ := I2.normalized ε₂ ε₃ e₂₃.inv e₂₃.hom h₂₃' h₂₃ e₂₃.hom_inv_id t N
  obtain ⟨k⟩ := I2.normalized ε₁ ε₃ _ _ h' h (e₁₂ ≪≫ e₂₃).hom_inv_id t M
  obtain ⟨combine⟩ := repointComp ε₂ ε₃ M p q r
    (curveChange_comp _ h₁₂' _ h₂₃' _ h' rfl t) (curveChange_snd _ h₂₃' t)
  exact ⟨j ≪≫ repointIso ε₃ q (M := N) (N := repoint ε₂ p M) i ≪≫ combine ≪≫ k.symm⟩

theorem comparison_comp
    (ε₁ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c₁)
    (ε₂ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c₂)
    (ε₃ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c₃)
    (e₁₂ : C₁ ≅ C₂) (e₂₃ : C₂ ≅ C₃)
    (h₁₂ : e₁₂.hom ≫ c₂ = c₁) (h₁₂' : e₁₂.inv ≫ c₁ = c₂)
    (h₂₃ : e₂₃.hom ≫ c₃ = c₂) (h₂₃' : e₂₃.inv ≫ c₂ = c₃)
    {D₁ : RelativePic0Designation R c₁} {D₂ : RelativePic0Designation R c₂}
    {D₃ : RelativePic0Designation R c₃}
    (h₁ : RepresentsRelSubPic c₁ ε₁ (algEquivZeroCut c₁ ε₁) D₁)
    (h₂ : RepresentsRelSubPic c₂ ε₂ (algEquivZeroCut c₂ ε₂) D₂)
    (h₃ : RepresentsRelSubPic c₃ ε₃ (algEquivZeroCut c₃ ε₃) D₃) :
    let h₁₃ : (e₁₂ ≪≫ e₂₃).hom ≫ c₃ = c₁ :=
      (Category.assoc _ _ _).trans ((congrArg (e₁₂.hom ≫ ·) h₂₃).trans h₁₂)
    let h₁₃' : (e₁₂ ≪≫ e₂₃).inv ≫ c₁ = c₃ :=
      (Category.assoc _ _ _).trans ((congrArg (e₂₃.inv ≫ ·) h₁₂').trans h₂₃')
    let θ₁₂ : SchemeHomOver D₁.toBase D₂.toBase :=
      (I2.exists_theta ε₁ ε₂ e₁₂.inv e₁₂.hom h₁₂' h₁₂ e₁₂.hom_inv_id h₁ h₂).choose
    let θ₂₃ : SchemeHomOver D₂.toBase D₃.toBase :=
      (I2.exists_theta ε₂ ε₃ e₂₃.inv e₂₃.hom h₂₃' h₂₃ e₂₃.hom_inv_id h₂ h₃).choose
    let θ₁₃ : SchemeHomOver D₁.toBase D₃.toBase :=
      (I2.exists_theta ε₁ ε₃ (e₁₂ ≪≫ e₂₃).inv (e₁₂ ≪≫ e₂₃).hom h₁₃' h₁₃
        (e₁₂ ≪≫ e₂₃).hom_inv_id h₁ h₃).choose
    θ₁₂.val ≫ θ₂₃.val = θ₁₃.val := by
  intro h h' f g j
  exact h₁.comparisonTriangle h₃ f g j
    ((I2.exists_theta ε₁ ε₂ _ _ h₁₂' h₁₂ e₁₂.hom_inv_id h₁ h₂).choose_spec _ _ h₁.poincare_mem)
    ((I2.exists_theta ε₂ ε₃ _ _ h₂₃' h₂₃ e₂₃.hom_inv_id h₂ h₃).choose_spec _ _
      (I2.Phi_cut ε₁ ε₂ _ _ h₁₂' h₁₂ e₁₂.hom_inv_id _ _ h₁.poincare_mem))
    ((I2.exists_theta ε₁ ε₃ _ _ h' h (e₁₂ ≪≫ e₂₃).hom_inv_id h₁ h₃).choose_spec _ _
      h₁.poincare_mem)
    (transport_comp ε₁ ε₂ ε₃ e₁₂ e₂₃ h₁₂ h₁₂' h₂₃ h₂₃' _ h₁.poincare)

end JacobianVarieties.Picard.CurveSectionComparison

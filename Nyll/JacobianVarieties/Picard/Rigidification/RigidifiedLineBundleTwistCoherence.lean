/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.ChangeRigidification
public import Nyll.JacobianVarieties.Picard.Representability.InversePairSections
public import Nyll.SchemeTheory.CategoryTheory.TensorInverseIso

/-! # Coherence of twists of rigidified line bundles -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.RelPicard.ChangeRigidification

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

/-- Test a triangle on the universal point of its source. The middle scheme
does not need to represent a functor. -/
theorem comparisonTriangle {R : Type u} [CommRing R] {C E Y : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {e : E ⟶ Spec (.of R)}
    {a : SchemeHomOver (𝟙 _) c} {b : SchemeHomOver (𝟙 _) e}
    {P : SubPicCondition c a} {Q : SubPicCondition e b}
    {D : RelativePic0Designation R c} {F : RelativePic0Designation R e}
    (h : RepresentsRelSubPic c a P D) (k : RepresentsRelSubPic e b Q F)
    {y : Y ⟶ Spec (.of R)} (f : SchemeHomOver D.toBase y)
    (g : SchemeHomOver y F.toBase) (j : SchemeHomOver D.toBase F.toBase)
    {z : SchemeHomOver D.toBase y}
    {M N : RigidifiedLineBundle e b D.toBase} {m : Q.P D.toBase M} {n : Q.P D.toBase N}
    (left : postComp f (h.classify _ _ h.poincare_mem) = z)
    (right : postComp g z = k.classify _ M m)
    (direct : postComp j (h.classify _ _ h.poincare_mem) = k.classify _ N n)
    (i : Nonempty (M.L ≅ N.L)) : f.val ≫ g.val = j.val := by
  have universal := h.classify_unique _ _ h.poincare_mem (schemeHomOverId D.toBase)
    ⟨h.poincare.pullbackAlongIdIso⟩
  rw [← universal] at left direct
  have agree := right.trans ((k.classifyOfIso _ M N m n i).trans direct.symm)
  rw [← left] at agree
  simpa only [postComp, schemeHomOverId_coe, Category.id_comp] using congrArg Subtype.val agree

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

namespace JacobianVarieties.Picard.Proofs.InversePairSections.Sub2c

theorem twist_trans {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)}
    (ε₁ ε₂ ε₃ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : RigidifiedLineBundle c ε₁ t) :
    Nonempty ((twist ε₂ ε₃ (twist ε₁ ε₂ M)).L ≅ (twist ε₁ ε₃ M).L) := by
  obtain ⟨i⟩ := RigidifiedLineBundle.normalizeBase ε₃ M.isInvertible
    (qinv_isInvertible ε₁ ε₂ M) (N := (twist ε₁ ε₂ M).L) (Iso.refl _)
  exact ⟨(RigidifiedLineBundle.twistNormalized ε₃ (twist ε₁ ε₂ M)).some ≪≫ i ≪≫
    (M.twistNormalized ε₃).some.symm⟩

theorem sectionComparison_comp {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)}
    (ε₁ ε₂ ε₃ : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D₁ D₂ D₃ : RelativePic0Designation R c}
    (h₁ : RepresentsRelSubPic c ε₁ (algEquivZeroCut c ε₁) D₁)
    (h₂ : RepresentsRelSubPic c ε₂ (algEquivZeroCut c ε₂) D₂)
    (h₃ : RepresentsRelSubPic c ε₃ (algEquivZeroCut c ε₃) D₃) :
    let θ₁₂ : SchemeHomOver D₁.toBase D₂.toBase := (exists_theta ε₁ ε₂ h₁ h₂).choose
    let θ₂₃ : SchemeHomOver D₂.toBase D₃.toBase := (exists_theta ε₂ ε₃ h₂ h₃).choose
    let θ₁₃ : SchemeHomOver D₁.toBase D₃.toBase := (exists_theta ε₁ ε₃ h₁ h₃).choose
    θ₁₂.val ≫ θ₂₃.val = θ₁₃.val := by
  intro f g j
  exact h₁.comparisonTriangle h₃ f g j
    ((exists_theta ε₁ ε₂ h₁ h₂).choose_spec _ _ h₁.poincare_mem)
    ((exists_theta ε₂ ε₃ h₂ h₃).choose_spec _ _
      (twist_cut ε₁ ε₂ _ _ h₁.poincare_mem))
    ((exists_theta ε₁ ε₃ h₁ h₃).choose_spec _ _ h₁.poincare_mem)
    (twist_trans ε₁ ε₂ ε₃ h₁.poincare)

end JacobianVarieties.Picard.Proofs.InversePairSections.Sub2c

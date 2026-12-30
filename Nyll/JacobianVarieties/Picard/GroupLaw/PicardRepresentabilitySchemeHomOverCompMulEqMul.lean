/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.InversePairIso
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPostCompMul

/-! # A classifying rule up to a base line preserves multiplication -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.ChangeRigidification

noncomputable section

namespace JacobianVarieties.Picard.Proofs.ClassifiedMultiplication

namespace I2
export JacobianVarieties.Picard.Proofs.InversePairIsoSections.I2
  (epsT epsT_comp Phi Phi_L Phi_congr Phi_natural Phi_cut exists_theta)
end I2

end JacobianVarieties.Picard.Proofs.ClassifiedMultiplication

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.PullbackCurveMap.P2mGenPull

theorem schemeHomOverComp_mul_eq_mul_of_forall_postComp_classify_eq
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (w : C ≅ C) (_hw : w.hom ≫ c = c) (hw' : w.inv ≫ c = c)
    (θ : SchemeHomOver D.toBase D.toBase)
    (hθ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (P₁ : RigidifiedLineBundle c ε t) (hP₁ : FibrewiseAlgEquivZero P₁)
        (P₂ : RigidifiedLineBundle c ε t) (hP₂ : FibrewiseAlgEquivZero P₂)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (P₂.L ≅ (Scheme.Modules.pullback (curveChange (c := c) (c' := c) w.inv hw' t)).obj
          P₁.L ⊗
          (Scheme.Modules.pullback (pullback.snd c t)).obj Q) →
        postComp θ (h.classify t P₁ hP₁) = h.classify t P₂ hP₂) :
    ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D.toBase),
      NeronModelInfra.schemeHomOverComp ((RepresentsRelSubPic.relativeGroupLaw (P :=
        algEquivZeroGroupCut _ _) h).mul s x y) θ =
        (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut _ _) h).mul s
          (NeronModelInfra.schemeHomOverComp x θ) (NeronModelInfra.schemeHomOverComp y θ) := by
  refine (comp_mul_eq_mul_comp_of_transform (P := algEquivZeroGroupCut c ε)
    (P' := algEquivZeroGroupCut c ε) h h (Phi (ε' := ε) w.inv hw')
    (fun t => hcut (ε' := ε) w.inv hw' t)
    (fun t => htensor (ε' := ε) w.inv hw' t)
    (fun t => hunit (ε := ε) (ε' := ε) w.inv hw' t) θ ?_).1
  intro T t M m
  let L := (Scheme.Modules.pullback (curveChange w.inv hw' t)).obj M.L
  have inv : Scheme.Modules.IsInvertible L := M.isInvertible.pullback _
  exact hθ t M m (Phi (ε' := ε) w.inv hw' t M) (hcut (ε' := ε) w.inv hw' t M m)
    (rigCorrection ε t L)
    (inv.pullback (rigSection c t ε)).dual.1 ⟨Iso.refl _⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

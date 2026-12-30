/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens

/-!
# Affine rectangles in a pullback

Transport the Stacks pushout of restricted section maps along the global
sections isomorphism of the affine base. The resulting equivalence is over
the original ring and takes pure tensors to products of the given pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

theorem Scheme.isAffineOpen_and_exists_algEquiv_tensor_sections_of_isPullback
    {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of R)) (fY : Y ⟶ Spec (CommRingCat.of R))
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom fX U
    let := Scheme.TwoAffineOpenCover.algebraOfHom fY V
    let := Scheme.TwoAffineOpenCover.algebraOfHom (p₁ ≫ fX) (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V)
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) ∧
    ∃ Φ : Γ(X, U) ⊗[R] Γ(Y, V) ≃ₐ[R] Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V),
      ∀ (a : Γ(X, U)) (b : Γ(Y, V)), Φ (a ⊗ₜ[R] b) =
        (p₁.appLE U (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) inf_le_left).hom a *
          (p₂.appLE V (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) inf_le_right).hom b := by
  intro iU iV iW
  let W := p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V
  let α := p₁.appLE U W inf_le_left
  let β := p₂.appLE V W inf_le_right
  have hBase := isAffineOpen_top (Spec (.of R))
  refine ⟨IsAffineOpen.inf_preimage_of_isPullback hP hBase hU le_top hV le_top rfl, ?_⟩
  have push : IsPushout (fX.sectionsRingMap U) (fY.sectionsRingMap V) α β := by
    have H := isPushout_appLE_of_isPullback hP hBase hU le_top hV le_top
      (show W = p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V from rfl)
    refine H.of_iso' (Scheme.ΓSpecIso (.of R)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  let : Algebra Γ(X, U) Γ(P, W) := α.hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(P, W) := β.hom.toAlgebra
  have left : fX.sectionsRingMap U ≫ α = (p₁ ≫ fX).sectionsRingMap W :=
    Scheme.Hom.sectionsRingMap_comp p₁ fX inf_le_left
  have : IsScalarTower R Γ(X, U) Γ(P, W) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom left.symm)
  have : IsScalarTower R Γ(Y, V) Γ(P, W) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (left.symm.trans push.w))
  have : Algebra.IsPushout R Γ(X, U) Γ(Y, V) Γ(P, W) :=
    CommRingCat.isPushout_iff_isPushout.mp push
  let e := Algebra.IsPushout.equiv R Γ(X, U) Γ(Y, V) Γ(P, W)
  refine ⟨e.restrictScalars R, fun x y => ?_⟩
  exact Algebra.IsPushout.equiv_tmul R Γ(X, U) Γ(Y, V) Γ(P, W) x y

theorem Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback
    {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of R)) (fY : Y ⟶ Spec (CommRingCat.of R))
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom fX U
    let := Scheme.TwoAffineOpenCover.algebraOfHom fY V
    let := Scheme.TwoAffineOpenCover.algebraOfHom (p₁ ≫ fX) (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V)
    IsAffineOpen (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) ∧
    ∃ Φ : Γ(X, U) ⊗[R] Γ(Y, V) ≃ₗ[R] Γ(P, p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V),
      ∀ (a : Γ(X, U)) (b : Γ(Y, V)), Φ (a ⊗ₜ[R] b) =
        (p₁.appLE U (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) inf_le_left).hom a *
          (p₂.appLE V (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) inf_le_right).hom b := by
  intro iU iV iW
  obtain ⟨h, e, he⟩ := Scheme.isAffineOpen_and_exists_algEquiv_tensor_sections_of_isPullback
    fX fY p₁ p₂ hP U hU V hV
  exact ⟨h, e.toLinearEquiv, he⟩

namespace Scheme.Pullback

theorem isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom f U
    let := Scheme.TwoAffineOpenCover.algebraOfHom g V
    let := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst f g ≫ f)
      (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)
    IsAffineOpen (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) ∧
    ∃ e : Γ(X, U) ⊗[R] Γ(Y, V) ≃ₐ[R]
        Γ(pullback f g, pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V),
      ∀ (a : Γ(X, U)) (b : Γ(Y, V)), e (a ⊗ₜ[R] b) =
        (pullback.fst f g).appLE U (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) inf_le_left a *
          (pullback.snd f g).appLE V (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V) inf_le_right
            b :=
  Scheme.isAffineOpen_and_exists_algEquiv_tensor_sections_of_isPullback
    f g _ _ (IsPullback.of_hasPullback f g) U hU V hV

end Scheme.Pullback

end AlgebraicGeometry

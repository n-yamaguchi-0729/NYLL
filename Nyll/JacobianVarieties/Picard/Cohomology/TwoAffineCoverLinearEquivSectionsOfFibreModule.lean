/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf

/-!
# Cohomology of two presentations of a fibre

The canonical pullback comparison transports two-affine-open covers and identifies the zeroth
and first cohomology of the associated fibre modules in both directions.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicGeometry.RelPicard

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem forall_exists_twoAffineOpenCover_linearEquiv_sectionsOf_fibreModule
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (hx : s ≫ t = x) (M : (pullback c t).Modules) :
    (∀ 𝒱 : (pullback c x).TwoAffineOpenCover,
      ∃ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
      Nonempty ((𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 ≃ₗ[k]
        (𝒱.sectionsOf (pullback.snd c x)
          ((Scheme.Modules.pullback
            (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t))).obj M)).H0) ∧
      Nonempty ((𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ≃ₗ[k]
        (𝒱.sectionsOf (pullback.snd c x)
          ((Scheme.Modules.pullback
            (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t))).obj M)).H1)) ∧
    (∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
      ∃ 𝒱 : (pullback c x).TwoAffineOpenCover,
      Nonempty ((𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 ≃ₗ[k]
        (𝒱.sectionsOf (pullback.snd c x)
          ((Scheme.Modules.pullback
            (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t))).obj M)).H0) ∧
      Nonempty ((𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ≃ₗ[k]
        (𝒱.sectionsOf (pullback.snd c x)
          ((Scheme.Modules.pullback
            (baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t))).obj M)).H1)) := by
  let e := fibreIso c t s x hx
  let comparison := fibreModuleIso c t s x hx M
  refine ⟨fun 𝒱 => ?_, fun 𝒲 => ?_⟩
  · obtain ⟨𝒲, _, _, h₀, h₁⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
      (fibreAt c t s) (pullback.snd c x) e (fibreIso_hom_snd c t s x hx) 𝒱 _ _ comparison
    exact ⟨𝒲, h₀, h₁⟩
  · obtain ⟨𝒱, _, _, h₀, h₁⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
      (pullback.snd c x) (fibreAt c t s) e.symm (fibreIso_inv_fibreAt c t s x hx) 𝒲 _ _
      (Scheme.Modules.isoPullbackInvOfIso e comparison)
    exact ⟨𝒱, h₀.map LinearEquiv.symm, h₁.map LinearEquiv.symm⟩

end AlgebraicGeometry.RelPicard
end ProofImplementation

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq

/-! # Algebraic equivalence of relative divisors -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.RelEffCartierDiv

theorem eq_of_isAlgEquivZero_of_nonempty_tensor_lineBundle_iso_lineBundle
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
      [GeometricallyIntegral f]
    {k : Type u} [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ S) [IsProper
      (pullback.snd f x)]
    (𝒱 : (pullback f x).TwoAffineOpenCover)
    {r₁ r₂ : ℕ} (E₁ : RelEffCartierDiv f r₁ x) (E₂ : RelEffCartierDiv f r₂ x)
    (ℒ : (pullback f x).Modules) (hℒ : Scheme.Modules.IsInvertible ℒ)
    (h0 : IsAlgEquivZero (pullback.snd f x) ℒ)
    (e : Nonempty (ℒ ⊗ E₂.lineBundle ≅ E₁.lineBundle)) :
    r₁ = r₂ := by
  let y := pullback.snd f x
  have : IsIntegral (pullback f x) := GeometricallyIntegral.isIntegral_of_subsingleton y
  have : SmoothOfRelativeDimension 1 y := SmoothOfRelativeDimension.pullback_snd 1 f x
  have invariant : 𝒱.eulerNumber y ℒ = 𝒱.eulerNumber y (𝟙_ (pullback f x).Modules) :=
    (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k y ℒ hℒ 𝒱).mp h0
  have first := 𝒱.eulerNumber_of_inverse_ideal y E₁.isInvertible_I E₁.isFinite E₁.finrank_eq
    (Scheme.Modules.IsInvertible.unit _) (λ_ E₁.lineBundle).symm
  have second := 𝒱.eulerNumber_of_inverse_ideal y E₂.isInvertible_I E₂.isFinite E₂.finrank_eq
    hℒ e.some.symm
  rw [invariant] at second
  exact Int.ofNat_injective (add_left_cancel (first.symm.trans second))

end AlgebraicGeometry.RelEffCartierDiv

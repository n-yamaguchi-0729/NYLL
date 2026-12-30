/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.Divisorial
public import Nyll.JacobianVarieties.WeilPairing.WeilDatumPairingEqPrincipalSub

/-!
# Torsion evaluation through Weil pairings
-/

@[expose] public section

namespace AlgebraicCurve.Pic0.torsion

/-- The character homomorphism agrees with the Weil pairing on representing divisors. -/
theorem exists_addMonoidHom_eval_eq_pairing {K F : Type*}
    [Field K] [Field F] [Algebra K F] {n : ℕ} [NeZero n] [HasPrincipalDivisors K F]
    (hrec : WeilReciprocity K F)
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → ∃ c : K, u = algebraMap K F c)
    (hmove : ∀ (x : Pic0.torsion K F n) (S : Finset (Place K F)),
      ∃ D : Divisor.degZero (K := K) (F := F),
        Pic0.mk D = (x : Pic0 K F) ∧
        (∀ v ∈ (D : Divisor K F).support, Place.IsRational v) ∧
        (∀ v ∈ (D : Divisor K F).support, v ∉ S)) :
    ∃ hom : Pic0.torsion K F n →+ Additive (HomPic0Gm K F n),
      ∀ (d : WeilDatum K F n) (x y : Pic0.torsion K F n),
        (∃ E : Divisor.degZero (K := K) (F := F),
          (E : Divisor K F) = d.D₁ ∧ Pic0.mk E = (x : Pic0 K F)) →
        (∃ E : Divisor.degZero (K := K) (F := F),
          (E : Divisor K F) = d.D₂ ∧ Pic0.mk E = (y : Pic0 K F)) →
        (Additive.toMul (hom x)) y = d.pairing := by
  obtain ⟨data⟩ := DivisorialWeilPairingData.nonempty_of_moving hrec hconst hmove
  refine ⟨data.toHom, ?_⟩
  rintro d x y ⟨E₁, hE₁, hx⟩ ⟨E₂, hE₂, hy⟩
  have hx' : d.classLeft = x := Subtype.ext
    ((congrArg Pic0.mk (Subtype.ext hE₁ : E₁ = d.degZeroLeft)).symm.trans hx)
  have hy' : d.classRight = y := Subtype.ext
    ((congrArg Pic0.mk (Subtype.ext hE₂ : E₂ = d.degZeroRight)).symm.trans hy)
  subst x
  subst y
  exact (data.toHom_apply_apply d.classLeft d.classRight).trans (data.compatible d)

end AlgebraicCurve.Pic0.torsion

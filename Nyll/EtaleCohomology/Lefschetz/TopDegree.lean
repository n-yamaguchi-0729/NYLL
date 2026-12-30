/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.CupPower
import Nyll.EtaleCohomology.Classical.AdicCupH0

/-!
# Testing the top Lefschetz operator on the unit

On a curve an injective trace turns the top-degree assertion into a single
nonvanishing test. Injectivity already forces the degree-two class itself
to be nonzero in positive dimension.
-/

public section

universe u

open AlgebraicGeometry EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [ConnectedSpace X]
    (η : rationalEllAdicCohomology ℓ X 2)

private theorem unit_ne_zero : rationalEllAdicCupUnit X ℓ ≠ 0 := by
  intro h
  have e := rationalEllAdicH0LinearEquiv_cupUnit X ℓ
  rw [h, map_zero] at e
  exact zero_ne_one e

/-- In positive dimension the top isomorphism on a connected scheme
forces the hyperplane class to be nonzero. -/
theorem ne_zero_of_top_lefschetzMap (n : ℕ) (hn : 0 < n)
    (h : Function.Bijective (lefschetzMap η n n le_rfl)) : η ≠ 0 := by
  have hb := (bijective_lefschetzMap_iff η n n le_rfl).mp h
  rw [Nat.sub_self] at hb
  intro hη
  have hs := cupPower_smul η 0 n 0 (rationalEllAdicCupUnit X ℓ)
  have hz : (0 : ℚ_[ℓ]) • η = η := (zero_smul _ η).trans hη.symm
  rw [hz, zero_pow hn.ne', zero_smul] at hs
  exact unit_ne_zero (hb.injective (hs.trans (map_zero _).symm))

private theorem bijective_of_scalar_formula {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (e : V ≃ₗ[K] K) (t : W →ₗ[K] K) (ht : Function.Injective t)
    (y : W) (hy : y ≠ 0) (h : ∀ x, f x = e x • y) :
    Function.Bijective f := by
  have hty : t y ≠ 0 := fun hz => hy (ht (hz.trans (map_zero t).symm))
  constructor
  · intro x z hxz
    have he := congrArg t hxz
    rw [h, h, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
    exact e.injective (mul_right_cancel₀ hty he)
  · intro z
    refine ⟨e.symm (t z / t y), ht ?_⟩
    rw [h, LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, div_mul_cancel₀ _ hty]

/-- In dimension one the test class is the divisor class itself. -/
theorem bijective_lefschetzMap_one_of_ne_zero
    (t : rationalEllAdicCohomology ℓ X 2 →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (ht : Function.Injective t) (hη : η ≠ 0) :
    ∀ i (hi : i ≤ 1), Function.Bijective (lefschetzMap η 1 i hi) := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with h | h
  · subst i
    exact bijective_lefschetzMap_zero η 1
  · obtain rfl : i = 1 := by omega
    apply (bijective_lefschetzMap_iff η 1 1 hi).mpr
    exact bijective_of_scalar_formula ((rationalEllAdicCup X ℓ 0 2 2 (zero_add 2)).flip η)
      (rationalEllAdicH0LinearEquiv X ℓ) t ht η hη
      (fun x => rationalEllAdicCup_zero_left X ℓ 2 x η)

end EtaleCohomology.Lefschetz

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicFiniteness
public import Nyll.EtaleCohomology.Classical.AdicPullback
import Nyll.EtaleCohomology.Classical.UniformReduction
import Nyll.EtaleCohomology.Duality.LocalizedPairing

/-!
# A single denominator for the action on finite cohomology

If a morphism acts by a scalar in rational cohomology, the same equality
holds on all finite levels after multiplication by one fixed nonzero
integer of the coefficient ring. Finite-level classes need not lift.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Duality

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {i : ℕ}

/-- An equality on rational cohomology gives a uniform bound for the defect
of the corresponding equality at finite level. -/
theorem exists_uniform_scalar_multiple (hf : Finite (finiteLevelCohomology X ℓ 0 i))
    (f : X ⟶ X) (c : ℤ_[ℓ])
    (h : ∀ x, rationalEllAdicCohomologyPullback ℓ f i x = algebraMap ℤ_[ℓ] ℚ_[ℓ] c • x) :
    ∃ d : ℤ_[ℓ]⁰, ∀ r x,
      d.val • finiteLevelCohomologyPullback ℓ f r i x = d.val • c • x := by
  have : Module.Finite ℤ_[ℓ] (ellAdicCohomology X ℓ i) :=
    finite_ellAdicCohomology_of_mod X ℓ i hf
  let δ := ellAdicCohomologyPullback ℓ f i - c • LinearMap.id
  have hδ : ∀ x, (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] δ x = 0 := by
    intro x
    have hh : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (ellAdicCohomologyPullback ℓ f i x) =
        algebraMap ℤ_[ℓ] ℚ_[ℓ] c • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x) :=
      (rationalEllAdicCohomologyPullback_tmul ℓ f i 1 x).symm.trans (h _)
    rw [IsScalarTower.algebraMap_smul] at hh
    dsimp only [δ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [TensorProduct.tmul_sub, hh, TensorProduct.tmul_smul, sub_self]
  obtain ⟨b, hb⟩ := exists_annihilator_of_tmul_zero ℚ_[ℓ] δ hδ
  obtain ⟨a, ha⟩ := exists_uniform_ellAdicProjection_multiple X ℓ i hf
  let p : ℤ_[ℓ]⁰ := ⟨ℓ, mem_nonZeroDivisors_of_ne_zero
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)⟩
  refine ⟨b * p ^ a, fun r x => ?_⟩
  obtain ⟨z, hz⟩ := ha r x
  have he : b.val • ellAdicCohomologyPullback ℓ f i z = b.val • c • z := by
    have h₀ := hb z
    dsimp only [δ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at h₀
    exact sub_eq_zero.mp ((smul_sub _ _ _).symm.trans h₀)
  have hp : ellAdicProjectionLinear X ℓ i r z = (p ^ a).val • x := by
    change ellAdicProjection X ℓ i r z = (ℓ : ℤ_[ℓ]) ^ a • x
    rw [hz, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have he' := congrArg (ellAdicProjectionLinear X ℓ i r) he
  have ht : ellAdicProjectionLinear X ℓ i r (ellAdicCohomologyPullback ℓ f i z) =
      finiteLevelCohomologyPullback ℓ f r i (ellAdicProjectionLinear X ℓ i r z) := rfl
  rw [map_smul, map_smul, map_smul, ht, hp, map_smul, smul_comm c] at he'
  rw [Submonoid.coe_mul, mul_smul, mul_smul]
  exact he'

end EtaleCohomology.Duality

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.ProperFiniteness
import Nyll.EtaleCohomology.Classical.ConstantModuleComparison
import Nyll.EtaleCohomology.Duality.CyclicTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopCohomologyCountAlgClosed

/-!
# Top cohomology on a smooth connected proper scheme

The additive comparison with the constant module gives cyclic top
cohomology with coefficients modulo each prime power. For rational
coefficients an injection into the ground field follows by reduction
modulo the prime and Nakayama.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical Stacks.EtaleCohomology

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]

include hℓ p d

/-- A trace isomorphism in top degree for the original finite coefficients. -/
theorem nonempty_top_finiteLevelCohomology_equiv (r : ℕ) :
    Nonempty (finiteLevelCohomology X ℓ r (2 * d) ≃+ ZMod (ℓ ^ (r + 1))) := by
  obtain ⟨e⟩ := nonempty_ext_unitSheaf_top_addEquiv_zmod_pow ℓ hℓ p d r
  let f := constantModuleExtAddEquiv (ZMod (ℓ ^ (r + 1))) X (2 * d)
  exact ⟨f.symm.trans e⟩

/-- An injective functional on rational top cohomology, with the Tate twist
trivialized over the algebraically closed base. -/
theorem exists_injective_top_trace :
    ∃ t : rationalEllAdicCohomology ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective t := by
  have := finite_ellAdicCohomology_of_smooth_proper hℓ p d (2 * d)
  obtain ⟨e⟩ := nonempty_top_finiteLevelCohomology_equiv hℓ p d 0
  have hker := ker_ellAdicProjectionLinear X ℓ (2 * d)
    (finite_finiteLevelCohomology_of_smooth_proper hℓ p d 0 (2 * d)) 0
  rw [zero_add, pow_one] at hker
  have et : Nonempty (finiteLevelCohomology X ℓ 0 (2 * d) ≃+ ZMod ℓ) := by
    have he : Nonempty (finiteLevelCohomology X ℓ 0 (2 * d) ≃+ ZMod (ℓ ^ (0 + 1))) := ⟨e⟩
    rwa [zero_add, pow_one] at he
  exact exists_injective_trace_of_prime_reduction ℚ_[ℓ]
    (ellAdicProjectionLinear X ℓ (2 * d) 0) hker et.some

end EtaleCohomology.Duality

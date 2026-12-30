/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.NumberTheory.Padics.ComplexEmbeddingExtension

/-!
# A complex embedding for a single weight comparison

No compatibility between embeddings at different primes is needed.
-/

public section

open Cardinal Stacks.LAdic

namespace EtaleCohomology

/-- A choice of complex coefficients for the weight argument. -/
theorem nonempty_padic_complex_embedding (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (ℚ_[ℓ] →+* ℂ) := by
  have hk : #ℂ_[ℓ] ≤ #ℂ := by
    rw [Cardinal.mk_complex]
    exact cardinal_mk_padicComplex_le ℓ
  have hu : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι, -⟩ := exists_ringHom_comp_algebraMap_eq_of_countable
    (algebraMap ℚ ℂ_[ℓ]).injective (algebraMap ℚ ℂ).injective hk hu
  exact ⟨ι.comp (algebraMap ℚ_[ℓ] ℂ_[ℓ])⟩

end EtaleCohomology

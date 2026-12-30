/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.RationalAdic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Nyll.EtaleCohomology.Classical.AdicProjection
import Mathlib.RingTheory.TensorProduct.Finite
import StacksFrontier.RingTheory.AdicCompletion.Finiteness

/-!
# Integral and rational finiteness from mod-ℓ finiteness

The kernel calculation embeds the quotient by each power of ℓ into
the corresponding finite group. Separatedness and the first of these
embeddings are enough for the adic finiteness criterion.
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace EtaleCohomology.Classical

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

/-- The projection to a finite level as a linear map over the ℓ-adic integers. -/
noncomputable def ellAdicProjectionLinear (a : ℕ) :
    ellAdicCohomology X ℓ i →ₗ[ℤ_[ℓ]] finiteLevelCohomology X ℓ a i where
  toAddHom := ellAdicProjection X ℓ i a
  map_smul' _ _ := rfl

/-- Reduction at level `a` has kernel the `(a+1)`st power of the maximal
ideal times the group, even if the group has torsion. -/
theorem ker_ellAdicProjectionLinear (h : Finite (finiteLevelCohomology X ℓ 0 i)) (a : ℕ) :
    LinearMap.ker (ellAdicProjectionLinear X ℓ i a) =
      IsLocalRing.maximalIdeal ℤ_[ℓ] ^ (a + 1) •
        (⊤ : Submodule ℤ_[ℓ] (ellAdicCohomology X ℓ i)) := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul]
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
  change ellAdicProjection X ℓ i a x = 0 ↔ _
  simp only [ellAdicProjection_eq_zero_iff X ℓ i h, Submodule.mem_top, true_and,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- Finite cohomology modulo ℓ implies finite generation of the integral
inverse limit. -/
theorem finite_ellAdicCohomology_of_mod (h : Finite (finiteLevelCohomology X ℓ 0 i)) :
    Module.Finite ℤ_[ℓ] (ellAdicCohomology X ℓ i) := by
  let I := IsLocalRing.maximalIdeal ℤ_[ℓ]
  apply Module.Finite.of_iInf_pow_smul_top_eq_bot_of_finite_quotient_smul_top I
  · apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot _).mpr
    apply ellAdicCohomology_ext
    intro a
    rw [map_zero]
    have ha := (iInf_le (fun n : ℕ => I ^ n •
      (⊤ : Submodule ℤ_[ℓ] (ellAdicCohomology X ℓ i))) (a + 1)) hx
    dsimp only [I] at ha
    rw [← ker_ellAdicProjectionLinear X ℓ i h a] at ha
    exact ha
  · have hker := ker_ellAdicProjectionLinear X ℓ i h 0
    rw [zero_add, pow_one] at hker
    have : Finite (ellAdicCohomology X ℓ i ⧸
        I • (⊤ : Submodule ℤ_[ℓ] (ellAdicCohomology X ℓ i))) := by
      dsimp only [I]
      rw [← hker]
      exact Finite.of_equiv _ (ellAdicProjectionLinear X ℓ i 0).quotKerEquivRange.symm.toEquiv
    exact Module.Finite.of_finite

/-- Finiteness in a single degree modulo ℓ suffices for finite-dimensional
rational cohomology in that degree. -/
theorem finiteDimensional_rationalEllAdicCohomology_of_mod
    (h : Finite (finiteLevelCohomology X ℓ 0 i)) :
    FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X i) := by
  have := finite_ellAdicCohomology_of_mod X ℓ i h
  exact inferInstanceAs (Module.Finite ℚ_[ℓ] (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (ellAdicCohomology X ℓ i)))

end EtaleCohomology.Classical

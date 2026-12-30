/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Localization

/-!
# Passage from finite coefficients to ℓ-adic coefficients in weak Lefschetz

For restriction to a hyperplane section, the boundary degree requires injectivity
and the lower degrees require bijectivity. Both properties pass to compatible
families and then to rational cohomology for any morphism of schemes.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : X ⟶ Y) (i : ℕ)

/-- Finite-level injectivity detects equality of integral cohomology classes. -/
theorem injective_ellAdicCohomologyPullback_of_finiteLevel
    (h : ∀ n, Function.Injective (finiteLevelCohomologyPullback ℓ f n i)) :
    Function.Injective (ellAdicCohomologyPullback ℓ f i) := by
  intro a b hab
  apply ellAdicCohomology_ext Y ℓ i
  intro n
  exact h n (congrArg (ellAdicProjection X ℓ i n) hab)

/-- Uniqueness of the preimage at each level forces compatibility with reduction. -/
theorem bijective_ellAdicCohomologyPullback_of_finiteLevel
    (h : ∀ n, Function.Bijective (finiteLevelCohomologyPullback ℓ f n i)) :
    Function.Bijective (ellAdicCohomologyPullback ℓ f i) := by
  refine ⟨injective_ellAdicCohomologyPullback_of_finiteLevel ℓ f i (fun n => (h n).1), ?_⟩
  intro x
  let y := fun n => ((h n).2 (x.val n)).choose
  have hy (n : ℕ) : finiteLevelCohomologyPullback ℓ f n i (y n) = x.val n :=
    ((h n).2 (x.val n)).choose_spec
  have compat (n : ℕ) : finiteLevelReduction Y ℓ n i (y (n + 1)) = y n := by
    apply (h n).1
    rw [finiteLevelCohomologyPullback_reduction, hy, hy]
    exact x.property n
  exact ⟨⟨y, compat⟩, ellAdicCohomology_ext X ℓ i hy⟩

/-- Flatness of the fraction field preserves the boundary-degree injection. -/
theorem injective_rationalEllAdicCohomologyPullback_of_finiteLevel
    (h : ∀ n, Function.Injective (finiteLevelCohomologyPullback ℓ f n i)) :
    Function.Injective (rationalEllAdicCohomologyPullback ℓ f i) := by
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ])
    (ellAdicCohomologyPullback ℓ f i) (injective_ellAdicCohomologyPullback_of_finiteLevel ℓ f i h)

/-- Finite-level bijectivity gives an isomorphism with rational coefficients. -/
theorem bijective_rationalEllAdicCohomologyPullback_of_finiteLevel
    (h : ∀ n, Function.Bijective (finiteLevelCohomologyPullback ℓ f n i)) :
    Function.Bijective (rationalEllAdicCohomologyPullback ℓ f i) :=
  ⟨injective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ f i (fun n => (h n).1),
    LinearMap.baseChange_surjective ℚ_[ℓ]
      (bijective_ellAdicCohomologyPullback_of_finiteLevel ℓ f i h).2⟩

end EtaleCohomology.Lefschetz

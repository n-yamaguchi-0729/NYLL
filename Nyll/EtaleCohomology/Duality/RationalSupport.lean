/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.FiniteSupport
import Nyll.EtaleCohomology.Classical.LocalizedKernel

/-!
# Rational cup with disjoint supports

Clear denominators separately on the two restrictions. The resulting
numerators vanish integrally on the two complementary parts, so that
their cup already vanishes before passing to rational coefficients.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Duality

/-- Vanishing of the rational cup with disjoint supports. -/
theorem rationalEllAdicCup_eq_zero_of_openComplement
    {X Y U : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] (hij : Set.range j.base = (Set.range i.base)ᶜ)
    (ℓ : ℕ) [Fact ℓ.Prime] {a b c : ℕ} (h : a + b = c)
    (x : rationalEllAdicCohomology ℓ X a) (y : rationalEllAdicCohomology ℓ X b)
    (hx : rationalEllAdicCohomologyPullback ℓ i a x = 0)
    (hy : rationalEllAdicCohomologyPullback ℓ j b y = 0) :
    rationalEllAdicCup X ℓ a b c h x y = 0 := by
  obtain ⟨s, v, hv, hs⟩ := exists_numerator_in_kernel ℚ_[ℓ]
    (ellAdicCohomologyPullback ℓ i a) x hx
  obtain ⟨t, w, hw, ht⟩ := exists_numerator_in_kernel ℚ_[ℓ]
    (ellAdicCohomologyPullback ℓ j b) y hy
  let P := rationalEllAdicCup X ℓ a b c h
  have hz : P (algebraMap ℤ_[ℓ] ℚ_[ℓ] s.val • x)
      (algebraMap ℤ_[ℓ] ℚ_[ℓ] t.val • y) = 0 := by
    refine (congrArg₂ (fun u z => P u z) hs ht).trans ?_
    exact (rationalEllAdicCup_tmul X ℓ a b c h 1 1 v w).trans (by
      rw [ellAdicCup_eq_zero_of_openComplement i j hij ℓ h v w hv hw,
        TensorProduct.tmul_zero]
      rfl)
  rw [map_smul, map_smul, LinearMap.smul_apply, ← mul_smul, ← map_mul] at hz
  apply (Submodule.smul_mem_iff_of_isUnit (⊥ : Submodule ℚ_[ℓ]
    (rationalEllAdicCohomology ℓ X c)) (IsLocalization.map_units ℚ_[ℓ] (t * s))).mp
  exact hz

end EtaleCohomology.Duality

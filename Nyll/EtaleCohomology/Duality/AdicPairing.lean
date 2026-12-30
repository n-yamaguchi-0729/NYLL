/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteLevelDetection
public import Nyll.EtaleCohomology.Classical.RationalAdicCup
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# From finite-level cup products to rational perfect pairings

The two complementary degrees are treated in both orders. Left separation
in both orders already suffices by finite dimensionality. In particular
no commutativity law for the two factors is needed here.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry EtaleCohomology.Classical
open scoped TensorProduct

namespace EtaleCohomology.Duality

private theorem isPerfPair_of_injective_both_orders {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (P : V →ₗ[K] W →ₗ[K] K) (Q : W →ₗ[K] V →ₗ[K] K)
    (hp : Function.Injective P) (hq : Function.Injective Q) : P.IsPerfPair := by
  have h₁ : Module.finrank K V ≤ Module.finrank K (Module.Dual K W) :=
    LinearMap.finrank_le_finrank_of_injective hp
  have h₂ : Module.finrank K W ≤ Module.finrank K (Module.Dual K V) :=
    LinearMap.finrank_le_finrank_of_injective hq
  rw [Subspace.dual_finrank_eq] at h₂
  have he := h₁.antisymm (by rw [Subspace.dual_finrank_eq]; exact h₂)
  exact LinearMap.IsPerfPair.of_bijective P
    ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hp⟩

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] {c : ℕ}

/-- The pairing obtained by composing the rational cup with a trace. -/
def tracePairing (t : rationalEllAdicCohomology ℓ X c →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    {a b : ℕ} (h : a + b = c) :
    rationalEllAdicCohomology ℓ X a →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X b →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  (rationalEllAdicCup X ℓ a b c h).compr₂ t

variable (hfin : ∀ i, Finite (finiteLevelCohomology X ℓ 0 i))
    (t : rationalEllAdicCohomology ℓ X c →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (ht : Function.Injective t)
    (hd : ∀ r a b (h : a + b = c) (x : finiteLevelCohomology X ℓ r a),
      (∀ y, finiteLevelCup X ℓ r a b c h x y = 0) → x = 0)

include hfin ht hd

private theorem injective_tracePairing {a b : ℕ} (h : a + b = c) :
    Function.Injective (tracePairing X ℓ t h) := by
  have : Module.Finite ℤ_[ℓ] (ellAdicCohomology X ℓ c) :=
    finite_ellAdicCohomology_of_mod X ℓ c (hfin c)
  refine injective_of_localized_pairing ℚ_[ℓ] (ellAdicCup X ℓ a b c h)
    t ht (tracePairing X ℓ t h) ?_ ?_
  · intro x y
    exact congrArg t ((rationalEllAdicCup_tmul X ℓ a b c h 1 1 x y).trans
      (by rw [one_mul]))
  · intro x hx
    exact tmul_eq_zero_of_finiteLevel_pairing X ℓ (hfin a) (hfin b)
      (fun r => finiteLevelCup X ℓ r a b c h)
      (fun r => finiteLevelCup_reduction X ℓ r a b c h)
      (fun r => hd r a b h) x (fun y n =>
        (congrArg (ellAdicProjection X ℓ c n) (hx y)).trans (map_zero _))

/-- Finite-level left separation in complementary degrees gives a perfect
pairing over the rational ℓ-adic field for every injective trace. -/
theorem isPerfPair_tracePairing_of_finiteLevel {a b : ℕ} (h : a + b = c) :
    (tracePairing X ℓ t h).IsPerfPair := by
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X a) :=
    finiteDimensional_rationalEllAdicCohomology_of_mod X ℓ a (hfin a)
  have : FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X b) :=
    finiteDimensional_rationalEllAdicCohomology_of_mod X ℓ b (hfin b)
  exact isPerfPair_of_injective_both_orders _ _
    (injective_tracePairing X ℓ hfin t ht hd h)
    (injective_tracePairing X ℓ hfin t ht hd ((add_comm b a).trans h))

end EtaleCohomology.Duality

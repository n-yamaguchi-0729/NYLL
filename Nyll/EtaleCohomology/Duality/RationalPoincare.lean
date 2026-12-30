/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.AdicPairing
public import Nyll.EtaleCohomology.Duality.LevelPoincare
public import Nyll.EtaleCohomology.Duality.TopTrace

/-!
# Rational Poincaré duality on smooth connected proper schemes

Finite-level duality separates one argument in every complementary
degree. Reduction modulo ℓ and Nakayama give an injective functional
on rational top cohomology. Every such functional gives perfect
rational cup pairings. This leaves the trace free to be normalized
by comparison with a hyperplane class.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Duality

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]

include hℓ p d

/-- Rational Poincaré duality for the actual NYLL cup product, for
any injective choice of trace. -/
theorem isPerfPair_tracePairing_of_smooth_proper
    (t : rationalEllAdicCohomology ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (ht : Function.Injective t) {a b : ℕ} (h : a + b = 2 * d) :
    (tracePairing X ℓ t h).IsPerfPair :=
  isPerfPair_tracePairing_of_finiteLevel X ℓ
    (finite_finiteLevelCohomology_of_smooth_proper hℓ p d 0) t ht
    (finiteLevelCup_eq_zero_left_of_smooth_proper hℓ p d) h

/-- One trace on top cohomology yields perfect pairings in every complementary degree. -/
theorem exists_perfect_rational_trace :
    ∃ t : rationalEllAdicCohomology ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective t ∧
      ∀ a b (h : a + b = 2 * d), (tracePairing X ℓ t h).IsPerfPair := by
  obtain ⟨t, ht⟩ := exists_injective_top_trace hℓ p d
  exact ⟨t, ht, fun _ _ => isPerfPair_tracePairing_of_smooth_proper hℓ p d t ht⟩

end EtaleCohomology.Duality

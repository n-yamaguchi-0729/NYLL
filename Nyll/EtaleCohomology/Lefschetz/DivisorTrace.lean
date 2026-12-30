/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.AdicPairing
public import Nyll.EtaleCohomology.Duality.RationalSupport
import Nyll.EtaleCohomology.Classical.CupAssociativity
import Nyll.EtaleCohomology.Duality.RationalPoincare
import Nyll.EtaleCohomology.Lefschetz.HyperplaneInduction
import Nyll.EtaleCohomology.Lefschetz.TraceFactorization

/-!
# Normalizing the trace of a hyperplane section

Let `η` vanish off a divisor `Y`. For any class `z` of complementary
degree the number `tr_X (z ∪ η)` depends only on its restriction to
`Y`. If `η` is nonzero, perfect duality detects it. Since the top
cohomology of `Y` injects into the coefficient field this gives a
normalization of its trace. The trace is evaluated with the lower
degree class on the left so that associativity suffices.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

section

variable {X Y : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime] (i : Y ⟶ X) (m : ℕ)
    (η : rationalEllAdicCohomology ℓ X 2)
    (t : rationalEllAdicCohomology ℓ X (2 * (m + 1)) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])

/-- A nonzero class supported on a closed subscheme determines the trace
there by factorization through restriction in degree `2 * m`. -/
theorem exists_divisor_trace [IsClosedImmersion i]
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (hij : Set.range j.base = (Set.range i.base)ᶜ)
    (hη : η ≠ 0) (hj : rationalEllAdicCohomologyPullback ℓ j 2 η = 0)
    (hp : (tracePairing X ℓ t (a := 2 * m) (b := 2) rfl).IsPerfPair)
    (u : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (hu : Function.Injective u) :
    ∃ v : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective v ∧
      ∀ z, t (rationalEllAdicCup X ℓ (2 * m) 2 (2 * (m + 1)) rfl z η) =
        v (rationalEllAdicCohomologyPullback ℓ i (2 * m) z) := by
  let P := tracePairing X ℓ t (a := 2 * m) (b := 2) rfl
  have : P.IsPerfPair := hp
  have hn : P.flip η ≠ 0 :=
    fun h => hη ((LinearMap.IsPerfPair.bijective_right P).injective
      (h.trans (map_zero P.flip).symm))
  refine exists_injective_trace_of_kernel (rationalEllAdicCohomologyPullback ℓ i (2 * m))
    (P.flip η) hn u hu ?_
  intro z hz
  exact (congrArg t (rationalEllAdicCup_eq_zero_of_openComplement i j hij ℓ
    (c := 2 * (m + 1)) rfl z η hz hj)).trans (map_zero t)

/-- Compatibility with the trace in every complementary bidegree needed
in the dimension induction. -/
theorem tracePairing_divisor (v : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (hv : ∀ z, t (rationalEllAdicCup X ℓ (2 * m) 2 (2 * (m + 1)) rfl z η) =
      v (rationalEllAdicCohomologyPullback ℓ i (2 * m) z))
    {a b : ℕ} (h : a + b = 2 * m) (y : rationalEllAdicCohomology ℓ X a)
    (x : rationalEllAdicCohomology ℓ X b) :
    tracePairing X ℓ t (a := a) (b := b + 2) (by omega) y
        (rationalEllAdicCup X ℓ b 2 (b + 2) rfl x η) =
      tracePairing Y ℓ v h (rationalEllAdicCohomologyPullback ℓ i a y)
        (rationalEllAdicCohomologyPullback ℓ i b x) := by
  have e := hv (rationalEllAdicCup X ℓ a b (2 * m) h y x)
  rw [rationalEllAdicCup_assoc X ℓ h (d := 2 * (m + 1)) (c := 2) (bc := b + 2) rfl rfl
    (by omega), rationalEllAdicCohomologyPullback_cup] at e
  exact e

end

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension m (j ≫ p)]
    (η : rationalEllAdicCohomology ℓ X 2)
    (U : X.Opens) (hu : Set.range U.ι.base = (Set.range j.base)ᶜ)
    (hη : η ≠ 0) (hs : rationalEllAdicCohomologyPullback ℓ U.ι 2 η = 0)

include hℓ p hu hη hs

/-- Adjointness and the cup formula for a nonzero class supported on
a smooth divisor. Both pairings are the original rational cup pairings. -/
theorem exists_traces_of_smooth_divisor :
    ∃ (t : rationalEllAdicCohomology ℓ X (2 * (m + 1)) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
      (v : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]),
      Function.Injective t ∧ Function.Injective v ∧
      ∀ a b (h : a + b = 2 * m) x y,
        tracePairing X ℓ t (a := a) (b := b + 2) (by omega) y
            (rationalEllAdicCup X ℓ b 2 (b + 2) rfl x η) =
          tracePairing Y ℓ v h (rationalEllAdicCohomologyPullback ℓ j a y)
            (rationalEllAdicCohomologyPullback ℓ j b x) := by
  obtain ⟨t, ht, hp⟩ := exists_perfect_rational_trace hℓ p (m + 1)
  obtain ⟨u, hu'⟩ := exists_injective_top_trace hℓ (j ≫ p) m
  obtain ⟨v, hv, he⟩ := exists_divisor_trace j m η t U.ι hu hη hs (hp _ _ rfl) u hu'
  exact ⟨t, v, ht, hv, fun _ _ h x y => tracePairing_divisor j m η t v he h y x⟩

/-- The Gysin map for a smooth divisor is adjoint to restriction. Its
composite with restriction is cup product with the supported class.
The pairing on the divisor uses the normalized trace. -/
theorem exists_gysin_of_smooth_divisor (a b : ℕ) (h : a + b = 2 * m) :
    ∃ (v : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
      (P : rationalEllAdicCohomology ℓ X (b + 2) →ₗ[ℚ_[ℓ]]
        rationalEllAdicCohomology ℓ X a →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
      (g : rationalEllAdicCohomology ℓ Y b →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X (b + 2)),
      Function.Injective v ∧ P.IsPerfPair ∧
      (∀ y x, P (g y) x = (tracePairing Y ℓ v h).flip y
        (rationalEllAdicCohomologyPullback ℓ j a x)) ∧
      ∀ x, g (rationalEllAdicCohomologyPullback ℓ j b x) =
        rationalEllAdicCup X ℓ b 2 (b + 2) rfl x η := by
  obtain ⟨t, v, ht, hv, he⟩ := exists_traces_of_smooth_divisor hℓ p m j η U hu hη hs
  have hab : a + (b + 2) = 2 * (m + 1) :=
    (Nat.add_assoc a b 2).symm.trans (congrArg (· + 2) h)
  let P := (tracePairing X ℓ t hab).flip
  have hP : P.IsPerfPair :=
    (isPerfPair_tracePairing_of_smooth_proper hℓ p (m + 1) t ht hab).flip
  obtain ⟨g, hadj, hclass⟩ := exists_gysin_of_trace j η a b P (tracePairing Y ℓ v h).flip
    (he a b h)
  exact ⟨v, P, g, hv, hP, hadj, hclass⟩

end EtaleCohomology.Lefschetz

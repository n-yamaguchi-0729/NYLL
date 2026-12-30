/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.HyperplaneStep

/-!
# The all-degree hyperplane induction step

The trace identity determines the action of the divisor without requiring
a separately constructed Gysin map. The geometric input on the section
has dimension parameter `m`, and the conclusion has parameter `m + 1`.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- A trace identity in one bidegree produces an adjoint to restriction
which sends the restriction of a class to its cup with the divisor.
This formulation also applies to the outer degrees without any hypothesis
on the monodromy in the middle degree. -/
theorem exists_gysin_of_trace (j : Y ⟶ X) (η : rationalEllAdicCohomology ℓ X 2) (a b : ℕ)
    (P : rationalEllAdicCohomology ℓ X (b + 2) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X a →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) [P.IsPerfPair]
    (Q : rationalEllAdicCohomology ℓ Y b →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ Y a →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (htrace : ∀ x y, P (rationalEllAdicCup X ℓ b 2 (b + 2) rfl x η) y =
      Q (rationalEllAdicCohomologyPullback ℓ j b x)
        (rationalEllAdicCohomologyPullback ℓ j a y)) :
    ∃ g : rationalEllAdicCohomology ℓ Y b →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X (b + 2),
      (∀ y x, P (g y) x = Q y (rationalEllAdicCohomologyPullback ℓ j a x)) ∧
      ∀ x, g (rationalEllAdicCohomologyPullback ℓ j b x) =
        rationalEllAdicCup X ℓ b 2 (b + 2) rfl x η := by
  let g := P.toPerfPair.symm.toLinearMap.comp
    ((rationalEllAdicCohomologyPullback ℓ j a).dualMap.comp Q)
  have hadj (y x) : P (g y) x = Q y (rationalEllAdicCohomologyPullback ℓ j a x) := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.apply_symm_toPerfPair_self]
    rfl
  refine ⟨g, hadj, fun x => ?_⟩
  apply (LinearMap.IsPerfPair.bijective_left P).injective
  exact LinearMap.ext fun y => (hadj _ y).trans (htrace x y).symm

/-- The induction step for a class whose restriction is Lefschetz on the section.
The identity `htrace` expresses compatibility with the divisor class. Only the
intersection form in the middle degree is required to be monodromy invariant. -/
theorem bijective_lefschetzMap_of_hyperplane (j : Y ⟶ X)
    (η : rationalEllAdicCohomology ℓ X 2) (m : ℕ)
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X m)]
    (P : ∀ (a i : ℕ), a + i = m → rationalEllAdicCohomology ℓ X (a + 2 * (i + 1)) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X a →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (Q : ∀ (a i : ℕ), a + i = m → rationalEllAdicCohomology ℓ Y (a + 2 * i) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ Y a →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (hP : ∀ a i h, (P a i h).IsPerfPair) (hQ : ∀ a i h, (Q a i h).IsPerfPair)
    (htrace : ∀ a i h x y,
      P a i h (rationalEllAdicCup X ℓ (a + 2 * i) 2 (a + 2 * (i + 1)) rfl x η) y =
        Q a i h (rationalEllAdicCohomologyPullback ℓ j (a + 2 * i) x)
          (rationalEllAdicCohomologyPullback ℓ j a y))
    (hbelow : ∀ a, a < m → ∀ r, Function.Bijective (finiteLevelCohomologyPullback ℓ j r a))
    (hmid : ∀ r, Function.Injective (finiteLevelCohomologyPullback ℓ j r m))
    {G : Type*} [Group G] (ρ : Representation ℚ_[ℓ] G (rationalEllAdicCohomology ℓ Y m))
    [ρ.IsSemisimpleRepresentation]
    (hinv : ∀ σ x y, Q m 0 rfl (ρ σ x) (ρ σ y) = Q m 0 rfl x y)
    (hcycles : LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants)
    (hY : ∀ i (hi : i ≤ m),
      Function.Bijective (lefschetzMap (rationalEllAdicCohomologyPullback ℓ j 2 η) m i hi)) :
    ∀ i (hi : i ≤ m + 1), Function.Bijective (lefschetzMap η (m + 1) i hi) := by
  have step (a i : ℕ) (h : a + i = m) : Function.Bijective (cupPower η a (i + 1)) := by
    let : (P a i h).IsPerfPair := hP a i h
    let : (Q a i h).IsPerfPair := hQ a i h
    obtain ⟨g, hadj, hclass⟩ := exists_gysin_of_trace j η a (a + 2 * i)
      (P a i h) (Q a i h) (htrace a i h)
    cases i with
    | zero =>
      have ha : a = m := h
      subst a
      exact bijective_cupPower_one_of_invariant_cycles j η m g (P m 0 rfl) (Q m 0 rfl)
        hmid hadj hclass ρ (hQ m 0 rfl).nondegenerate hinv hcycles
    | succ i =>
      apply (bijective_cupPower_succ_iff_of_weak j η a (i + 1) g (P a _ h) (Q a _ h)
        (hbelow a (by omega)) hadj hclass).mpr
      have hy := (bijective_lefschetzMap_iff _ m (i + 1) (by omega)).mp (hY (i + 1) (by omega))
      rwa [show m - (i + 1) = a by omega] at hy
  intro i hi
  cases i with
  | zero => exact bijective_lefschetzMap_zero η _
  | succ i => exact (bijective_lefschetzMap_iff η _ _ hi).mpr (step _ i (by omega))

end EtaleCohomology.Lefschetz

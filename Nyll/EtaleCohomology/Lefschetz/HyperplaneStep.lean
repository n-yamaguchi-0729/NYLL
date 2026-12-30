/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.CupPower
public import Nyll.EtaleCohomology.Lefschetz.MiddleDegree
public import Nyll.EtaleCohomology.Lefschetz.WeakPullback

/-!
# Reduction of the Lefschetz isomorphism to a hyperplane section

The geometry is separated from the induction. We use the actual restriction
and cup product on rational ℓ-adic cohomology. The adjunction, intersection
class formula, finite-level weak Lefschetz and monodromy hypotheses remain
explicit. See Deligne, *La conjecture de Weil II*, 4.1.1–4.1.4.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (j : Y ⟶ X)
  (η : rationalEllAdicCohomology ℓ X 2)

/-- Below the middle degree of the section, finite-level weak Lefschetz and
perfect duality identify the two bijectivity assertions. For dimension
`a + i + 1` of `X` this is the induction step when `0 < i`. -/
theorem bijective_cupPower_succ_iff_of_weak (a i : ℕ)
    (g : rationalEllAdicCohomology ℓ Y (a + 2 * i) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X (a + 2 * (i + 1)))
    (P : rationalEllAdicCohomology ℓ X (a + 2 * (i + 1)) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X a →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) [P.IsPerfPair]
    (Q : rationalEllAdicCohomology ℓ Y (a + 2 * i) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ Y a →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) [Q.IsPerfPair]
    (hweak : ∀ r, Function.Bijective (finiteLevelCohomologyPullback ℓ j r a))
    (hadj : ∀ y x, P (g y) x = Q y (rationalEllAdicCohomologyPullback ℓ j a x))
    (hclass : ∀ x, g (rationalEllAdicCohomologyPullback ℓ j (a + 2 * i) x) =
      rationalEllAdicCup X ℓ (a + 2 * i) 2 (a + 2 * (i + 1)) rfl x η) :
    Function.Bijective (cupPower η a (i + 1)) ↔
      Function.Bijective (cupPower (rationalEllAdicCohomologyPullback ℓ j 2 η) a i) := by
  have hr := bijective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ j a hweak
  have hg := (bijective_gysin_iff_bijective_restriction _ g P Q hadj).mpr hr
  rw [cupPower_succ_eq_gysin_comp η a i j g hclass]
  exact (Function.Bijective.of_comp_iff' hg _).trans (Function.Bijective.of_comp_iff _ hr)

/-- In the middle degree of the section, injectivity at each finite level
suffices once the invariant cycles and geometric semisimplicity are known. -/
theorem bijective_cupPower_one_of_invariant_cycles (m : ℕ)
    [FiniteDimensional ℚ_[ℓ] (rationalEllAdicCohomology ℓ X m)]
    (g : rationalEllAdicCohomology ℓ Y m →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X (m + 2))
    (P : rationalEllAdicCohomology ℓ X (m + 2) →ₗ[ℚ_[ℓ]]
      rationalEllAdicCohomology ℓ X m →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) [P.IsPerfPair]
    (B : LinearMap.BilinForm ℚ_[ℓ] (rationalEllAdicCohomology ℓ Y m))
    (hweak : ∀ r, Function.Injective (finiteLevelCohomologyPullback ℓ j r m))
    (hadj : ∀ y x, P (g y) x = B y (rationalEllAdicCohomologyPullback ℓ j m x))
    (hclass : ∀ x, g (rationalEllAdicCohomologyPullback ℓ j m x) =
      rationalEllAdicCup X ℓ m 2 (m + 2) rfl x η)
    {G : Type*} [Group G] (ρ : Representation ℚ_[ℓ] G (rationalEllAdicCohomology ℓ Y m))
    [ρ.IsSemisimpleRepresentation] (hB : B.Nondegenerate)
    (hinv : ∀ σ x y, B (ρ σ x) (ρ σ y) = B x y)
    (hcycles : LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants) :
    Function.Bijective (cupPower η m 1) := by
  have hr := injective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ j m hweak
  rw [cupPower_succ_eq_gysin_comp η m 0 j g hclass]
  exact bijective_gysin_comp_restriction_of_invariant_cycles _ g P B hr hadj ρ hB hinv hcycles

end EtaleCohomology.Lefschetz

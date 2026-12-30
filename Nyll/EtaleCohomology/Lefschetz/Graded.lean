/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.CupPower

/-!
# Lefschetz maps in all degrees

In negative degrees cohomology is zero. Keeping the source degree
integral is essential when the exponent is larger than the dimension,
since natural number subtraction would replace it by degree zero.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- The cohomology of the constant sheaf extended by zero in negative degrees. -/
def gradedCohomology (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) : ℤ → ModuleCat.{u} ℚ_[ℓ]
  | .ofNat d => rationalEllAdicCohomology ℓ X d
  | .negSucc _ => ModuleCat.of ℚ_[ℓ] PUnit.{u + 1}

/-- Negative cohomology groups vanish before any geometric hypothesis. -/
theorem subsingleton_gradedCohomology_of_neg (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    {d : ℤ} (hd : d < 0) : Subsingleton (gradedCohomology ℓ X d) := by
  cases d with
  | ofNat d =>
    change (d : ℤ) < 0 at hd
    omega
  | negSucc d => exact inferInstanceAs (Subsingleton PUnit.{u + 1})

variable (η : rationalEllAdicCohomology ℓ X 2) (n i : ℕ)

/-- The iterated cup map without a bound on the exponent. -/
def gradedLefschetzMap :
    gradedCohomology ℓ X ((n : ℤ) - i) →ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ X (n + i) :=
  if hi : i ≤ n then
    (lefschetzMap η n i hi).comp (LinearEquiv.cast (R := ℚ_[ℓ])
      (M := fun d => ↥(gradedCohomology ℓ X d)) (Int.ofNat_sub hi).symm).toLinearMap
  else 0

/-- Reindexing the source gives the usual map for exponents at most the dimension. -/
theorem bijective_gradedLefschetzMap_iff (hi : i ≤ n) :
    Function.Bijective (gradedLefschetzMap η n i) ↔
      Function.Bijective (lefschetzMap η n i hi) := by
  rw [gradedLefschetzMap, dite_eq_left hi]
  exact Function.Bijective.of_comp_iff (lefschetzMap η n i hi)
    (LinearEquiv.cast (R := ℚ_[ℓ]) (M := fun d => ↥(gradedCohomology ℓ X d))
      (Int.ofNat_sub hi).symm).bijective

end EtaleCohomology.Lefschetz

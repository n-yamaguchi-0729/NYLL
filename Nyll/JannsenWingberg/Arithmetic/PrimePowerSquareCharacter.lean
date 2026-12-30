/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.FiniteCyclotomicContinuity
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction

/-! # The actual continuous Q-squared root character with Q a prime power -/

@[expose] public section

namespace JannsenWingberg.CyclotomicMarking

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable (p : ℕ) [Fact p.Prime]
variable [∀ i : ℕ, HasEnoughRootsOfUnity L (p ^ i)]

/-- Continuity of the supplied root action keeps the caller's Q-squared
coefficient ring, where Q=p^s, and the literal underlying exponent map. -/
noncomputable def primePowerSquareRootCharacter (s : ℕ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)) :
    Gal(L/K) →ₜ* (ZMod ((p ^ s) ^ 2))ˣ where
  toMonoidHom := hζ.autToPow K
  continuous_toFun := by
    have hContinuousAt (N : ℕ) [NeZero N] (hN : p ^ (s * 2) = N)
        {ξ : L} (hξ : IsPrimitiveRoot ξ N) : Continuous (hξ.autToPow K) := by
      subst N
      exact (primePowerRootCharacter K L p (s * 2) hξ).continuous_toFun
    exact hContinuousAt ((p ^ s) ^ 2) (pow_mul p s 2) hζ

/-- Reduction of the actual Q-squared root character is the actual
Q-th root character, for any supplied primitive roots at both levels. -/
theorem primePowerSquareRootCharacter_reduce (s : ℕ) {ζ η : L}
    (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)) (hη : IsPrimitiveRoot η (p ^ s))
    (g : Gal(L/K)) :
    ZMod.unitsMap (dvd_pow_self (p ^ s) (by decide : (2 : ℕ) ≠ 0))
        (primePowerSquareRootCharacter K L p s hζ g) =
      primePowerRootCharacter K L p s hη g :=
  autToPow_unitsMap_of_dvd (dvd_pow_self (p ^ s) (by decide : (2 : ℕ) ≠ 0)) hζ hη g

end JannsenWingberg.CyclotomicMarking

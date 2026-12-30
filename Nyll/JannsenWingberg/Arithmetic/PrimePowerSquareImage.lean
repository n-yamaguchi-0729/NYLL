/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimePowerSquareCharacter
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicImageFromDepth

/-! # The exact actual image for the Q-squared continuous character -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {p : ℕ} [Fact p.Prime]
variable [∀ i : ℕ, HasEnoughRootsOfUnity L (p ^ i)]

/-- The actual continuous character on Q²-th roots has the entire kernel
of reduction modulo Q as its subgroup image at the given fixed-root depth. -/
theorem image_primePowerSquareRootCharacter_of_fixed_depth (hp2 : 2 < p)
    (H : Subgroup Gal(L/K)) (s : ℕ) (hs : 0 < s)
    (hFixed : ∀ η : L, IsPrimitiveRoot η (p ^ s) → ∀ g ∈ H, g η = η)
    (hMoved : ∃ η : L, IsPrimitiveRoot η (p ^ (s + 1)) ∧ ∃ g ∈ H, g η ≠ η)
    {ζ : L} (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)) :
    H.map (primePowerSquareRootCharacter K L p s hζ).toMonoidHom =
      (ZMod.unitsMap (dvd_pow_self (p ^ s) (by decide : (2 : ℕ) ≠ 0))).ker := by
  have hsn : s + 1 ≤ s * 2 := by omega
  have hImageAt (N : ℕ) [NeZero N] (hN : p ^ (s * 2) = N)
      {ξ : L} (hξ : IsPrimitiveRoot ξ N) :
      H.map (hξ.autToPow K) =
        (ZMod.unitsMap (hN ▸ Nat.pow_dvd_pow p
          (Nat.le_trans (Nat.le_succ s) hsn))).ker := by
    subst N
    exact image_primePowerAutToPow_eq_kernel_of_fixed_depth hp2 H s (s * 2)
      hs hsn hFixed hMoved hξ
  exact hImageAt ((p ^ s) ^ 2) (pow_mul p s 2) hζ

end JannsenWingberg.CyclotomicMarking

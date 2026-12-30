/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicImageFromDepth
public import Nyll.JannsenWingberg.FiniteAlgebra.ScalarOrientationFromKernel

/-! # The actual finite scalar orientation at an arbitrary positive root depth -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {p : ℕ} [Fact p.Prime]

/-- At Q=p^s the same actual root action has scalar orientation modulo Q².
Both conclusions follow from fixing at depth s and moving at depth s+1. -/
theorem primePower_scalarOrientation_of_fixed_depth (hp2 : 2 < p)
    (H : Subgroup (L ≃ₐ[K] L)) (s : ℕ) (hs : 0 < s)
    (hFixed : ∀ η : L, IsPrimitiveRoot η (p ^ s) → ∀ g ∈ H, g η = η)
    (hMoved : ∃ η : L, IsPrimitiveRoot η (p ^ (s + 1)) ∧ ∃ g ∈ H, g η ≠ η)
    {ζ : L} (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)) :
    let θ := (hζ.autToPow K).comp H.subtype
    (∀ g, ∃ k : ZMod ((p ^ s) ^ 2),
      (θ g : ZMod ((p ^ s) ^ 2)) - 1 = k * ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2))) ∧
    ∃ g, (θ g : ZMod ((p ^ s) ^ 2)) = 1 - ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2)) := by
  intro θ
  have hsn : s + 1 ≤ s * 2 := by omega
  have hImageAt (N : ℕ) [NeZero N] (hN : p ^ (s * 2) = N)
      {ξ : L} (hξ : IsPrimitiveRoot ξ N) :
      H.map (hξ.autToPow K) =
        (ZMod.unitsMap (hN ▸ Nat.pow_dvd_pow p
          (Nat.le_trans (Nat.le_succ s) hsn))).ker := by
    subst N
    exact image_primePowerAutToPow_eq_kernel_of_fixed_depth hp2 H s (s * 2)
      hs hsn hFixed hMoved hξ
  have hRange : θ.range =
      (ZMod.unitsMap (dvd_pow_self (p ^ s) (by decide : (2 : ℕ) ≠ 0))).ker := by
    change ((hζ.autToPow K).comp H.subtype).range = _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact hImageAt ((p ^ s) ^ 2) (pow_mul p s 2) hζ
  exact ProCGroups.FiniteAlgebra.scalarOrientation_of_range_eq_kernel (p ^ s) θ hRange

end JannsenWingberg.CyclotomicMarking

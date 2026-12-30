/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicFixedDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicOrientationFromDepth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A witnessed prime-power orientation of the actual wild intersection -/

public section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The same finite-index intersection has a positive root depth and an actual
root at Q² whose actual character supplies both scalar-orientation conditions. -/
theorem exists_padicWild_intersection_scalarOrientation (hp2 : 2 < p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Q.IsMaximal]
    (U : Subgroup Gal(Ωp/Kp)) (hU : U.index ≠ 0) :
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : Ωp, IsPrimitiveRoot ζ (p ^ n) →
        ∀ g ∈ padicWildSubgroup p Q ⊓ U, g ζ = ζ) ∧
      (∃ ζ : Ωp, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        ∃ g ∈ padicWildSubgroup p Q ⊓ U, g ζ ≠ ζ) ∧
      ∃ (ζ : Ωp) (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)),
        let θ := (hζ.autToPow Kp).comp (padicWildSubgroup p Q ⊓ U).subtype
        (∀ g, ∃ k : ZMod ((p ^ s) ^ 2),
          (θ g : ZMod ((p ^ s) ^ 2)) - 1 = k * ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2))) ∧
        ∃ g, (θ g : ZMod ((p ^ s) ^ 2)) = 1 - ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2)) := by
  obtain ⟨s, hs, hFixed, hMoved⟩ := exists_padicWild_intersection_fixed_depth hp2 Q U hU
  let : NeZero (((p ^ s) ^ 2 : ℕ) : Kp) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ωp ((p ^ s) ^ 2)
  exact ⟨s, hs, hFixed, hMoved, ζ, hζ,
    primePower_scalarOrientation_of_fixed_depth hp2 (padicWildSubgroup p Q ⊓ U)
      s hs (hFixed s le_rfl) hMoved hζ⟩

end JannsenWingberg.CyclotomicMarking

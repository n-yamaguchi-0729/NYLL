/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-! # Reduction of the actual cyclotomic action between two finite levels -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The exponent of the actual action on any primitive `N`-th root reduces
to its exponent on any primitive `n`-th root when `n` divides `N`.
No compatibility of the two chosen roots is assumed. -/
theorem autToPow_unitsMap_of_dvd {N n : ℕ} [NeZero N] [NeZero n]
    (hnN : n ∣ N) {ζ η : L} (hζ : IsPrimitiveRoot ζ N)
    (hη : IsPrimitiveRoot η n) (σ : L ≃ₐ[K] L) :
    ZMod.unitsMap hnN (hζ.autToPow K σ) = hη.autToPow K σ := by
  have hηpow : η ^ N = 1 := by
    obtain ⟨d, hd⟩ := hnN
    rw [hd, pow_mul, hη.pow_eq_one, one_pow]
  obtain ⟨i, -, hpower⟩ := hζ.eq_pow_of_pow_eq_one hηpow
  have haction : η ^ (hζ.autToPow K σ : ZMod N).val = σ η := by
    rw [← hpower, ← pow_mul, Nat.mul_comm i, pow_mul,
      hζ.autToPow_spec K σ, map_pow]
  have heq : η ^ (hζ.autToPow K σ : ZMod N).val =
      η ^ (hη.autToPow K σ : ZMod n).val :=
    haction.trans (hη.autToPow_spec K σ).symm
  have hmod := (hη.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp heq
  rw [← hη.eq_orderOf] at hmod
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  exact ((ZMod.natCast_eq_natCast_iff
    (hζ.autToPow K σ : ZMod N).val (hη.autToPow K σ : ZMod n).val n).mpr hmod).trans
      (ZMod.natCast_zmod_val (hη.autToPow K σ : ZMod n))

end JannsenWingberg.CyclotomicMarking

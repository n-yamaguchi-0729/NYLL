/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicRamificationIndex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Nyll.JannsenWingberg.Arithmetic.CyclotomicRamification

/-! # Principal-unit depth over a p-adic field containing the prime roots of unity -/

public section

namespace LocalFieldTheory

open DiscreteValuationField.LocalField
open scoped ValuativeRel

/-- A p-adic extension containing a primitive p-th root has a positive integral depth
`e / (p - 1)`, where the native ideal ramification index agrees with the normalized
valuation of p. The same depth gives the ideal-power bound for p in the unit filtration. -/
theorem exists_padicCyclotomicDepth (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra ℚ_[p] F]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation F)]
    {ζ : F} (hζ : IsPrimitiveRoot ζ p) :
    ∃ k : ℕ, 0 < k ∧
      (𝓂[F] : Ideal 𝒪[F]).ramificationIdx 𝒪[ℚ_[p]] = (p - 1) * k ∧
      (p : 𝒪[F]) ∈ (𝓂[F] : Ideal 𝒪[F]) ^ ((p - 1) * k) ∧
      ramificationIndexOfWithZeroValuation (localIntegerValuation F) / (p - 1) = k := by
  have hRes := residueCharacteristic_localIntegerValuation_padicExtension p F
  have hRoot :
      IsPrimitiveRoot ζ (ofWithZeroValuation (localIntegerValuation F)).residueCharacteristic :=
    hRes.symm ▸ hζ
  have hDiv := residueCharacteristic_sub_one_dvd_ramificationIndex_of_root F hRoot
  rw [hRes] at hDiv
  obtain ⟨k, hk⟩ := hDiv
  have hPos := ramificationIndexOfWithZeroValuation_pos (localIntegerValuation F)
  rw [hk] at hPos
  have hpSub : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hkPos : 0 < k := (mul_pos_iff_of_pos_left hpSub).mp hPos
  have hIndex := (ramificationIdx_padic_eq_ramificationIndex p F).trans hk
  have hMem := natCast_mem_maximalIdeal_pow_padicRamificationIdx p F
  rw [hIndex] at hMem
  refine ⟨k, hkPos, hIndex, hMem, ?_⟩
  rw [hk, Nat.mul_div_cancel_left _ hpSub]

end LocalFieldTheory

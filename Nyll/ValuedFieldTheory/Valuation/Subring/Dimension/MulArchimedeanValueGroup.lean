/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.PowValuationEqValuationNatCastZpow

/-! # The Archimedean value group over a nontrivial rational prime -/

@[expose] public section

theorem ValuationSubring.mulArchimedean_valueGroup_of_isAlgebraic_of_valuation_natCast_lt_one
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (A : ValuationSubring K) {p : ℕ} (hp : p.Prime) (hAp : A.valuation (p : K) < 1) :
    MulArchimedean A.ValueGroup := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let v := A.valuation
  let π := v (p : K)
  have hπ : 0 < π := (v.pos_iff).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨fun x y hy ↦ ?_⟩
  rcases le_or_gt x 1 with hx | hx
  · exact ⟨1, by rw [pow_one]; exact hx.trans hy.le⟩
  obtain ⟨g, rfl⟩ := A.valuation_surjective x
  obtain ⟨h, rfl⟩ := A.valuation_surjective y
  have hg : g ≠ 0 := (v.ne_zero_iff).mp (zero_lt_one.trans hx).ne'
  have hh : h ≠ 0 := (v.ne_zero_iff).mp (zero_lt_one.trans hy).ne'
  obtain ⟨a, ha, k, hk⟩ := A.exists_pow_valuation_eq_valuation_natCast_zpow_of_isAlgebraic hp hAp hg
  obtain ⟨b, hb, l, hl⟩ := A.exists_pow_valuation_eq_valuation_natCast_zpow_of_isAlgebraic hp hAp hh
  have hlneg : l < 0 := (one_lt_zpow_iff_right_of_lt_one₀ hπ hAp).mp
    (hl ▸ one_lt_pow₀ hy hb.ne')
  have hexp : l * (k.natAbs : ℤ) ≤ k := calc
    _ ≤ (-1 : ℤ) * k.natAbs := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    _ ≤ k := by rw [neg_one_mul]; omega
  refine ⟨b * k.natAbs, (le_self_pow₀ hx.le ha.ne').trans ?_⟩
  calc
    v g ^ a = π ^ k := hk
    _ ≤ π ^ (l * (k.natAbs : ℤ)) := zpow_le_zpow_right_of_le_one₀ hπ hAp.le hexp
    _ = (π ^ l) ^ k.natAbs := by rw [zpow_mul, zpow_natCast]
    _ = v h ^ (b * k.natAbs) := by rw [← hl, pow_mul]

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.NormalizedPolynomial
public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.AevalDivEqAevalDivAddAevalInvDiv

import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.Ring.RingNF

/-! # Truncating a valuation-ring polynomial fraction at infinity -/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace ValuationSubring_exists_aeval_div_eq_aeval_div_add_inv_pow_mul_add_aeval_inv

open Polynomial

namespace E4Sol

open ValuationSubring.NormalizedPolynomial

variable {L : Type*} [Field L] (A : ValuationSubring L)

variable {F : Type*} [Field F] [Algebra L F]

/-- A polynomial fraction with a good denominator admits a truncation of any order. -/
theorem IsLam.exists_eq_aeval_add_pow_mul {g x : F} (hg : Transcendental L g)
    (hx : IsLam A g x) (m : ℕ) :
    ∃ r : L[X], ACoeff A r ∧ r.degree < m ∧ ∃ x', IsLam A g x' ∧ x = aeval g r + g ^ m * x' := by
  induction m generalizing x with
  | zero =>
    refine ⟨0, ACoeff.zero A, WithBot.bot_lt_coe 0, x, hx, ?_⟩
    rw [map_zero, pow_zero, one_mul, zero_add]
  | succ n ih =>
    obtain ⟨a, ha, y, hy, hxy⟩ := hx.exists_eq_add_mul A hg
    obtain ⟨r, hr, hdeg, z, hz, hyz⟩ := ih hy
    refine ⟨C a + X * r, ACoeff.add A (ACoeff.C A ha) (ACoeff.mul A (ACoeff.X A) hr),
      ?_, z, hz, ?_⟩
    · rw [degree_lt_iff_coeff_zero] at hdeg ⊢
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Nat.zero_lt_succ n |>.trans_le hj))
      rw [coeff_add, coeff_C_succ, coeff_X_mul, hdeg k (Nat.le_of_succ_le_succ hj), zero_add]
    · rw [hxy, hyz, map_add, map_mul, aeval_C, aeval_X, pow_succ']
      ring

end E4Sol

open E4Sol ValuationSubring.NormalizedPolynomial in
/-- Split a normalized polynomial fraction and truncate its part in the inverse variable. -/
theorem _root_.ValuationSubring.exists_aeval_div_eq_aeval_div_add_inv_pow_mul_add_aeval_inv
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    (p t : L[X]) (hp : ∀ j, p.coeff j ∈ A)
    (ht : ∃ d, A.valuation (t.coeff d) = 1 ∧ ∀ j, j ≠ d → A.valuation (t.coeff j) < 1)
    (m : ℕ) :
    ∃ p₁ t₁ q s r : L[X],
      (∀ j, p₁.coeff j ∈ A) ∧ (∀ j, q.coeff j ∈ A) ∧ (∀ j, r.coeff j ∈ A) ∧ r.degree < m ∧
      (A.valuation (t₁.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (t₁.coeff j) < 1) ∧
      (A.valuation (s.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (s.coeff j) < 1) ∧
      aeval f p / aeval f t =
        aeval f p₁ / aeval f t₁ + (f⁻¹) ^ m * (aeval f⁻¹ q / aeval f⁻¹ s) + aeval f⁻¹ r := by
  let g := f⁻¹
  have hg : Transcendental L g := fun h ↦ hf (IsAlgebraic.inv_iff.mp h)
  obtain ⟨p₁, t₁, q₀, s₀, hp₁, hq₀, ht₁, hs₀, hdec⟩ :=
    ValuationSubring.exists_aeval_div_eq_aeval_div_add_aeval_inv_div A hf p t hp ht
  let first := aeval f p₁ / aeval f t₁
  let tail := aeval f p / aeval f t - first
  have htail : tail = aeval g q₀ / aeval g s₀ := by
    dsimp only [tail, first, g]
    rw [hdec, add_sub_cancel_left]
  have hlam : IsLam A g tail :=
    ⟨q₀, s₀, hq₀, hs₀, (eq_div_iff (aeval_ne_zero_of_isGood A hg hs₀)).mp htail⟩
  obtain ⟨r, hr, hdeg, y, hy, hrem⟩ := IsLam.exists_eq_aeval_add_pow_mul A hg hlam m
  obtain ⟨q, s, hq, hs, hy⟩ := hy
  have hydiv : y = aeval g q / aeval g s :=
    (eq_div_iff (aeval_ne_zero_of_isGood A hg hs)).mpr hy
  refine ⟨p₁, t₁, q, s, r, hp₁, hq, hr, hdeg, ht₁, hs, ?_⟩
  calc
    aeval f p / aeval f t = tail + first := (sub_add_cancel _ _).symm
    _ = first + g ^ m * (aeval g q / aeval g s) + aeval g r := by
      rw [hrem, hydiv]
      ac_rfl

end ValuationSubring_exists_aeval_div_eq_aeval_div_add_inv_pow_mul_add_aeval_inv
end AlgebraicCurves.Valuations.Proofs
end ProofImplementation

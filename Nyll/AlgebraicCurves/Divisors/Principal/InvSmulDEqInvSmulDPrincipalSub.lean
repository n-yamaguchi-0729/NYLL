/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Derivation.MapPowChar
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Divisor inv smul D eq inv smul D of is Principal sub
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Divisor_inv_smul_D_eq_inv_smul_D_of_isPrincipal_sub

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve
open _root_.AlgebraicCurve

namespace DlogRecipeWD

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem D_pow_char (p : ℕ) [CharP K p] (h : F) : D K F (h ^ p) = 0 := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  exact Derivation.map_pow_char_eq_zero (D K F) p h

theorem dlog_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ • D K F (a * b) = a⁻¹ • D K F a + b⁻¹ • D K F b := by
  have productRule : D K F (a * b) = (a * b) • (a⁻¹ • D K F a + b⁻¹ • D K F b) := by
    rw [Derivation.leibniz, smul_add, smul_smul, smul_smul,
      mul_assoc a b b⁻¹, mul_inv_cancel₀ hb, mul_one,
      mul_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel₀ ha, mul_one, add_comm]
  rw [productRule, smul_smul, inv_mul_cancel₀ (mul_ne_zero ha hb), one_smul]

theorem dlog_algebraMap (c : K) : (algebraMap K F c)⁻¹ • D K F (algebraMap K F c) = 0 := by
  simp only [Derivation.map_algebraMap, smul_zero]

theorem dlog_eq_of_isPrincipal_sub (p : ℕ) [CharP K p]
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → u ∈ (algebraMap K F).range)
    {D₁ D₂ : Divisor K F} (h : Divisor.IsPrincipal (D₁ - D₂))
    {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h₁ : ∀ v : Place K F, (p : ℤ) * D₁ v = v.ord f₁)
    (h₂ : ∀ v : Place K F, (p : ℤ) * D₂ v = v.ord f₂) :
    f₁⁻¹ • D K F f₁ = f₂⁻¹ • D K F f₂ := by
  obtain ⟨g, hg, coeff⟩ := h
  have nz := pow_ne_zero p hg
  have same (v : Place K F) : v.ord f₁ = v.ord (g ^ p * f₂) := by
    rw [v.ord_mul nz hf₂, ← zpow_natCast, v.ord_zpow, ← coeff v, sub_apply,
      mul_sub, h₁ v, h₂ v, sub_add_cancel]
  obtain ⟨c, factor⟩ := Divisor.exists_constant_mul_of_orders_eq hconst hf₁
    (mul_ne_zero nz hf₂) same
  have scalar : algebraMap K F c ≠ 0 := by
    intro hc
    exact hf₁ (by rw [factor, hc, zero_mul])
  rw [factor, dlog_mul scalar (mul_ne_zero nz hf₂), dlog_mul nz hf₂,
    dlog_algebraMap, D_pow_char p, smul_zero, zero_add, zero_add]

end DlogRecipeWD

end AlgebraicCurve

end

theorem _root_.AlgebraicCurve.Divisor.inv_smul_D_eq_inv_smul_D_of_isPrincipal_sub
    (K F : Type*) [Field K] [Field F] [Algebra K F] (p : ℕ) [CharP K p]
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : AlgebraicCurve.Place K F, v.ord u = 0) →
      u ∈ (algebraMap K F).range)
    (D₁ D₂ : AlgebraicCurve.Divisor K F) (h : AlgebraicCurve.Divisor.IsPrincipal (D₁ - D₂))
    (f₁ f₂ : F) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h₁ : ∀ v : AlgebraicCurve.Place K F, (p : ℤ) * D₁ v = v.ord f₁)
    (h₂ : ∀ v : AlgebraicCurve.Place K F, (p : ℤ) * D₂ v = v.ord f₂) :
    f₁⁻¹ • KaehlerDifferential.D K F f₁ = f₂⁻¹ • KaehlerDifferential.D K F f₂ :=
  AlgebraicCurve.DlogRecipeWD.dlog_eq_of_isPrincipal_sub p hconst h hf₁ hf₂ h₁ h₂
end AlgebraicCurves.Divisors.Proofs.Divisor_inv_smul_D_eq_inv_smul_D_of_isPrincipal_sub
end ProofImplementation

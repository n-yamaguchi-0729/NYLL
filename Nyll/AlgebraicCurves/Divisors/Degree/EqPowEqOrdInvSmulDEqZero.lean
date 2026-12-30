module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Differentials.Cartier.PthPowerKernel
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Divisor exists eq pow and eq ord of inv smul D eq zero
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Divisor_exists_eq_pow_and_eq_ord_of_inv_smul_D_eq_zero

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve
open _root_.AlgebraicCurve

namespace DlogRecipeKer

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_eq_pow_and_eq_ord_of_dlog_eq_zero [PerfectField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (t : F) (hsepK : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F)
    (hdt : D K F t ≠ 0) {D₀ : Divisor K F} {f : F} (hf : f ≠ 0)
    (hD : ∀ v : Place K F, (p : ℤ) * D₀ v = v.ord f) (h0 : f⁻¹ • D K F f = 0) :
    ∃ g : F, g ≠ 0 ∧ f = g ^ p ∧ ∀ v : Place K F, D₀ v = v.ord g := by
  have : CharP F p := (algebraMap K F).charP_iff_charP p |>.mp inferInstance
  have vanish : D K F f = 0 := by
    calc
      _ = f • (f⁻¹ • D K F f) := by rw [smul_smul, mul_inv_cancel₀ hf, one_smul]
      _ = 0 := by rw [h0, smul_zero]
  obtain ⟨g, root⟩ := PthPower.exists_eq_pow_of_D_eq_zero (K := K) t
    (PthPower.isSeparable_adjoinPthPowers_of_isSeparable_adjoin (ℓ := p) t hsepK) hdt vanish
  have hn := (Fact.out : p.Prime).ne_zero
  refine ⟨g, ?_, root, Divisor.orders_of_power_root (A := D₀) hn (fun v => (hD v).symm) root⟩
  intro zero
  exact hf (root.trans (by rw [zero, zero_pow hn]))

end DlogRecipeKer

end AlgebraicCurve

end

theorem _root_.AlgebraicCurve.Divisor.exists_eq_pow_and_eq_ord_of_inv_smul_D_eq_zero
    (K F : Type*) [Field K] [Field F] [Algebra K F] [PerfectField K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (t : F) (hsepK : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F)
    (hdt : KaehlerDifferential.D K F t ≠ 0)
    (D : AlgebraicCurve.Divisor K F) (f : F) (hf : f ≠ 0)
    (hD : ∀ v : AlgebraicCurve.Place K F, (p : ℤ) * D v = v.ord f)
    (h0 : f⁻¹ • KaehlerDifferential.D K F f = 0) :
    ∃ g : F, g ≠ 0 ∧ f = g ^ p ∧ ∀ v : AlgebraicCurve.Place K F, D v = v.ord g :=
  AlgebraicCurve.DlogRecipeKer.exists_eq_pow_and_eq_ord_of_dlog_eq_zero p t hsepK hdt hf hD h0
end AlgebraicCurves.Divisors.Proofs.Divisor_exists_eq_pow_and_eq_ord_of_inv_smul_D_eq_zero
end ProofImplementation

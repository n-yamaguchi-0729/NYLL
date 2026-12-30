module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.Logarithmic
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular

/-!
# Regular logarithmic differentials from local Frobenius factors
-/

public section

namespace AlgebraicCurves.Differentials.Proofs.Dlog_mem_regularDifferentials_of_forall_dvd_ord

open AlgebraicCurve KaehlerDifferential

namespace P2mWs11R5

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem dlog_inv {g : F} (hg : g ≠ 0) : dlog K g⁻¹ = - dlog K g := by
  unfold dlog
  rw [inv_inv, Derivation.leibniz_inv, smul_smul, ← neg_smul]
  have cancel : g * -(g⁻¹ ^ 2) = -g⁻¹ := by
    rw [mul_neg, pow_two, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
  rw [cancel]

theorem dlog_zpow (n : ℤ) {g : F} (hg : g ≠ 0) : dlog K (g ^ n) = n • dlog K g := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul] using
      (dlog_pow (K := K) k hg)
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, ← inv_zpow,
      zpow_natCast, dlog_pow _ (inv_ne_zero hg), dlog_inv hg, neg_smul, natCast_zsmul,
      smul_neg]

theorem charP_zsmul_eq_zero (p : ℕ) [CharP F p] (ω : Ω[F⁄K]) : (p : ℤ) • ω = 0 := by
  rw [← Int.cast_smul_eq_zsmul F, Int.cast_natCast, CharP.cast_eq_zero, zero_smul]

private theorem localFactor (v : Place K F) (p : ℕ) {f : F} (hf : f ≠ 0)
    (h : (p : ℤ) ∣ v.ord f) :
    ∃ u y : F, v.ord u = 0 ∧ f = u * y ^ p := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, e⟩ := v.exists_unit_mul_zpow hf hπ
  obtain ⟨m, hm⟩ := h
  refine ⟨((u : v.toValuationSubring) : F), (π : F) ^ m, v.ord_coe_unit u, ?_⟩
  rw [hm, mul_comm (p : ℤ) m, zpow_mul, zpow_natCast] at e
  exact e

theorem main [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [∀ w : Place K F, w.DCoordGenerates] (p : ℕ) [Fact p.Prime] [CharP F p]
    {f : F} (hf : f ≠ 0) (h : ∀ v : Place K F, (p : ℤ) ∣ v.ord f) :
    f⁻¹ • KaehlerDifferential.D K F f ∈ AlgebraicCurve.regularDifferentials K F := by
  apply mem_regularDifferentials_iff.mpr
  intro v
  obtain ⟨u, y, hu, e⟩ := localFactor v p hf (h v)
  have nu : u ≠ 0 := by
    intro hz
    exact hf (by rw [e, hz, zero_mul])
  have ny : y ≠ 0 := by
    intro hz
    exact hf (by rw [e, hz, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
  have reduce : dlog K f = dlog K u := by
    rw [e, dlog_mul nu (pow_ne_zero p ny), dlog_pow_char p ny, add_zero]
  have du := v.differentialCoeff_D_mem_of_mem (v.mem_toValuationSubring_of_ord_nonneg hu.ge)
  have iu : u⁻¹ ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_ord_nonneg (by rw [v.ord_inv, hu, neg_zero])
  refine ⟨_, mul_mem iu du, reduce.trans ?_⟩
  exact (congrArg (fun ω : Ω[F⁄K] => u⁻¹ • ω)
    (v.differentialCoeff_smul_dCoord (D K F u)).symm).trans (mul_smul _ _ _).symm

end P2mWs11R5

theorem _root_.AlgebraicCurve.dlog_mem_regularDifferentials_of_forall_dvd_ord
    (K F : Type*) [Field K] [Field F] [Algebra K F] [PerfectField K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {f : F} (hf : f ≠ 0) (h : ∀ v : AlgebraicCurve.Place K F, (p : ℤ) ∣ v.ord f) :
    f⁻¹ • KaehlerDifferential.D K F f ∈ AlgebraicCurve.regularDifferentials K F :=
  P2mWs11R5.main p hf h

end AlgebraicCurves.Differentials.Proofs.Dlog_mem_regularDifferentials_of_forall_dvd_ord

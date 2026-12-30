/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Differentials.Cartier.DlogCartierOperatorFixed
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.IsRegularDiffDlogDvdOrd
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.DvdOrdIsRegularDiffDlog
public import Nyll.AlgebraicCurves.Divisors.Degree.DegZeroOrdEqMulDvdOrd
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.MkEqDvdOrdMemTorsion

import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero

/-! # A valuation criterion for membership in the Cartier fixed space -/

universe u v

@[expose] public section

open KaehlerDifferential

namespace AlgebraicCurve.Pic0

theorem range_eq_setOf_cartier_fixed_and_isRegularDiff
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hsemi : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hker : ∀ f : F, C (D K F f) = 0)
    (hlog : ∀ f : F, C (f ^ (p - 1) • D K F f) = D K F f)
    (δ : Pic0.torsion K F p →+ Ω[F⁄K])
    (hδ : ∀ (y : Pic0.torsion K F p) (E : Divisor.degZero (K := K) (F := F)) (g : F),
        Pic0.mk E = (y : Pic0 K F) → g ≠ 0 →
        (∀ v : Place K F, (p : ℤ) * (E : Divisor K F) v = v.ord g) →
        δ y = g⁻¹ • D K F g) :
    Set.range δ = {ω : Ω[F⁄K] | C ω = ω ∧ AlgebraicCurve.IsRegularDiff K F ω} := by
  have hp : p.Prime := Fact.out
  ext ω
  let admissible : Prop := ∃ g : F, g ≠ 0 ∧ (∀ v : Place K F, (p : ℤ) ∣ v.ord g) ∧
    ω = g⁻¹ • D K F g
  refine Iff.trans (show ω ∈ Set.range δ ↔ admissible from ?_) ?_
  · constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨A, g, e, hg, div, ord⟩ := exists_mk_eq_and_dvd_ord_of_mem_torsion y.property
      exact ⟨g, hg, div, hδ y A g e hg fun v => (ord v).symm⟩
    · rintro ⟨g, hg, div, rfl⟩
      obtain ⟨A, ord⟩ := Divisor.exists_degZero_ord_eq_mul_of_dvd_ord
        (K := K) hp.ne_zero hg div
      have killed : Pic0.mk A ∈ Pic0.torsion K F p := by
        apply mem_torsion.mpr
        unfold Pic0.mk
        rw [← map_zsmul]
        apply (mk_eq_zero_iff _).mpr
        refine ⟨g, hg, fun v => ?_⟩
        rw [AddSubgroupClass.coe_zsmul, smul_apply, smul_eq_mul, ord]
      exact ⟨⟨Pic0.mk A, killed⟩, hδ _ A g rfl hg fun v => (ord v).symm⟩
  · constructor
    · rintro ⟨g, hg, div, rfl⟩
      refine ⟨?_, isRegularDiff_dlog_of_dvd_ord p x (g := g) div⟩
      have scale : g ^ p • (g⁻¹ • D K F g) = g ^ (p - 1) • D K F g := by
        rw [smul_smul, ← pow_sub_one_mul hp.ne_zero g, mul_inv_cancel_right₀ hg]
      apply (smul_right_injective _ hg)
      dsimp only
      rw [← hsemi, scale, hlog, smul_inv_smul₀ hg]
    · rintro ⟨fixed, reg⟩
      obtain ⟨g, hg, rfl⟩ := exists_dlog_of_cartierOperator_fixed p x C hsemi hker hlog ω fixed
      exact ⟨g, hg, dvd_ord_of_isRegularDiff_dlog p x reg, rfl⟩

end AlgebraicCurve.Pic0

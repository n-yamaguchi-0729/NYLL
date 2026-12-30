/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Differentials.EqSmulDCoordUniformizerPowMulMem
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # Cartier on a simple pole

A prescribed residue is equivalent to regularity after subtracting the
corresponding logarithmic differential. The Cartier laws fix this logarithmic
generator and extract the Frobenius root of its scalar.
-/

@[expose] public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem integral_remainder (v : Place K F) (f : F) (r : K) :
    v.HasValue (v.uniformizer * f) r ↔
      f - algebraMap K F r * v.uniformizer⁻¹ ∈ v.toValuationSubring := by
  have factor : v.uniformizer * f - algebraMap K F r =
      v.uniformizer * (f - algebraMap K F r * v.uniformizer⁻¹) := by
    rw [mul_sub, mul_left_comm, mul_inv_cancel₀ v.uniformizer_ne_zero, mul_one]
  rw [v.hasValue_iff_vanishesAt_sub, factor, v.vanishesAt_iff, v.integral_iff_order]
  generalize f - algebraMap K F r * v.uniformizer⁻¹ = a
  rcases eq_or_ne a 0 with rfl | nz
  · rw [mul_zero, v.ord_zero]
    exact iff_of_true (.inl rfl) le_rfl
  · rw [or_iff_right (mul_ne_zero v.uniformizer_ne_zero nz),
      v.ord_mul v.uniformizer_ne_zero nz, v.ord_uniformizer]
    omega

theorem hasSimpleResidue_iff_regular_sub_log (v : Place K F) (ω : Ω[F⁄K]) (r : K) :
    v.HasSimpleResidue ω r ↔
      v.IsRegularAt (ω - algebraMap K F r • (v.uniformizer⁻¹ • v.dCoord)) := by
  rw [smul_smul]
  constructor
  · rintro ⟨f, rfl, value⟩
    exact ⟨_, (integral_remainder v f r).mp value, (sub_smul _ _ _).symm⟩
  · rintro ⟨g, regular, eq⟩
    refine ⟨g + algebraMap K F r * v.uniformizer⁻¹, ?_, ?_⟩
    · rw [add_smul, ← eq, sub_add_cancel]
    · rwa [integral_remainder, add_sub_cancel_right]

theorem isRegularAt_and_hasSimplePoleAt_and_hasSimpleResidue_of_cartierLaws_of_finiteDimensional
    {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hC1 : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hC2 : ∀ f : F, C (KaehlerDifferential.D K F f) = 0)
    (hC3 : ∀ f : F, C (f ^ (p - 1) • KaehlerDifferential.D K F f) = KaehlerDifferential.D K F f)
    (v : AlgebraicCurve.Place K F) (ω : Ω[F⁄K]) :
    (v.IsRegularAt ω → v.IsRegularAt (C ω)) ∧
      (v.HasSimplePoleAt ω → v.HasSimplePoleAt (C ω)) ∧
      (∀ r : K, v.HasSimpleResidue ω r → ∃ s : K, s ^ p = r ∧ v.HasSimpleResidue (C ω) s) := by
  have hp : p.Prime := Fact.out
  have bound := exists_eq_smul_dCoord_and_uniformizer_pow_mul_mem_of_cartierLaws
    p x C hC1 hC2 hC3 v
  have regular (η : Ω[F⁄K]) (h : v.IsRegularAt η) : v.IsRegularAt (C η) := by
    obtain ⟨f, hf, eq⟩ := h
    obtain ⟨g, image, mem⟩ := bound η 0 f eq (by rwa [pow_zero, one_mul])
    rw [zero_add, Nat.div_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos), pow_zero, one_mul] at mem
    exact ⟨g, mem, image⟩
  refine ⟨regular ω, ?_, ?_⟩
  · rintro ⟨f, hf, eq⟩
    obtain ⟨g, image, mem⟩ := bound ω 1 f eq (by rwa [pow_one])
    rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.div_self hp.pos, pow_one] at mem
    exact ⟨g, mem, image⟩
  · intro r residue
    let s := (frobeniusEquiv K p).symm r
    have root : s ^ p = r := (frobeniusEquiv K p).apply_symm_apply r
    let η := v.uniformizer⁻¹ • v.dCoord
    have fixed : C η = η := by
      apply smul_right_injective _ v.uniformizer_ne_zero
      change v.uniformizer • C η = v.uniformizer • η
      rw [← hC1]
      unfold η
      rw [smul_smul, smul_smul, mul_inv_cancel₀ v.uniformizer_ne_zero, one_smul]
      have lower : v.uniformizer ^ p * v.uniformizer⁻¹ = v.uniformizer ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ v.uniformizer_ne_zero, mul_one]
      rw [lower, v.dCoord_eq, hC3]
    refine ⟨s, root, (v.hasSimpleResidue_iff_regular_sub_log _ _).mpr ?_⟩
    have image := regular _ ((v.hasSimpleResidue_iff_regular_sub_log ω r).mp residue)
    change v.IsRegularAt (C (ω - algebraMap K F r • η)) at image
    rwa [map_sub, ← root, map_pow, hC1, fixed] at image

end AlgebraicCurve.Place

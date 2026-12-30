/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreResidueIdentityAlong
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Places.Basic
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral
import Nyll.AlgebraicCurves.Cohomology.SerrePairingTraceAlongEqSerrePairingPullback

/-! # Traces of differentials with simple poles

Regularity is detected by testing the residue against integral multipliers.
The fibre identity transfers this test to the base. Using the parameter as
an extra multiplier gives the corresponding result for simple poles.
-/

public section

open KaehlerDifferential IsLocalRing

namespace AlgebraicCurves.Places.Proofs.SimpleResidueTraceSum.AlgebraicCurve.ResTraceAlgClosedProof

open _root_.AlgebraicCurve

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem algebraMap_residueField_bijective [IsAlgClosed K] [IsCurveOver K F] (v : Place K F) :
    Function.Bijective (algebraMap K v.ResidueField) := by
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)

theorem trace_residueField_algebraMap [IsAlgClosed K] [IsCurveOver K F] (v : Place K F)
    (r : K) : Algebra.trace K v.ResidueField (algebraMap K v.ResidueField r) = r := by
  have dim : Module.finrank K v.ResidueField = 1 :=
    IsCurveOver.deg_eq_one_of_isAlgClosed v
  rw [Algebra.trace_algebraMap, dim, one_smul]

private theorem trace_injective [IsAlgClosed K] [IsCurveOver K F] (v : Place K F) :
    Function.Injective (Algebra.trace K v.ResidueField) :=
  by
    have left : Function.LeftInverse (algebraMap K v.ResidueField)
        (Algebra.trace K v.ResidueField) := by
      intro z
      obtain ⟨r, rfl⟩ := (algebraMap_residueField_bijective v).2 z
      rw [trace_residueField_algebraMap]
    exact left.injective

theorem trace_residueField_eq_zero_iff [IsAlgClosed K] [IsCurveOver K F] (v : Place K F)
    (z : v.ResidueField) : Algebra.trace K v.ResidueField z = 0 ↔ z = 0 := by
  exact map_eq_zero_iff _ (trace_injective v)

theorem eq_algebraMap_of_trace_eq [IsAlgClosed K] [IsCurveOver K F] (v : Place K F)
    {z : v.ResidueField} {s : K} (h : Algebra.trace K v.ResidueField z = s) :
    z = algebraMap K v.ResidueField s := by
  exact trace_injective v (h.trans (trace_residueField_algebraMap v s).symm)

theorem exists_pow_mul_not_mem (v : Place K F) {T : F} (hT : T ∉ v.toValuationSubring) :
    ∃ k : ℕ, v.uniformizer ^ k * T ∉ v.toValuationSubring ∧
      v.uniformizer ^ (k + 1) * T ∈ v.toValuationSubring := by
  have nz : T ≠ 0 := fun e => hT (e.symm ▸ zero_mem _)
  have neg := lt_of_not_ge (mt v.integral_iff_order.mpr hT)
  have shifted (n : ℕ) : v.ord (v.uniformizer ^ n * T) = n + v.ord T := by
    rw [v.ord_mul (pow_ne_zero n v.uniformizer_ne_zero) nz, ← zpow_natCast, v.ord_zpow,
      v.ord_uniformizer, mul_one]
  refine ⟨(-v.ord T - 1).toNat, ?_, ?_⟩
  · rw [v.integral_iff_order, shifted]
    omega
  · rw [v.integral_iff_order, shifted]
    omega

theorem residue_ne_zero_of_not_mem (v : Place K F) {y : F} (hy : y ∉ v.toValuationSubring)
    (hπy : v.uniformizer * y ∈ v.toValuationSubring) :
    residue v.toValuationSubring ⟨v.uniformizer * y, hπy⟩ ≠ 0 := by
  have nz : y ≠ 0 := fun e => hy (e.symm ▸ zero_mem _)
  have neg := lt_of_not_ge (mt v.integral_iff_order.mpr hy)
  rw [ne_eq, residue_eq_zero_iff, v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos,
    or_iff_right (mul_ne_zero v.uniformizer_ne_zero nz), v.ord_mul v.uniformizer_ne_zero nz,
    v.ord_uniformizer]
  omega

theorem exists_eq_uniformizer_mul_of_not_isUnit (w : Place K F) {a : F}
    (ha : a ∈ w.toValuationSubring) (hu : ¬ IsUnit (⟨a, ha⟩ : w.toValuationSubring)) :
    ∃ b ∈ w.toValuationSubring, a = w.uniformizer * b := by
  have vanishing := (w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos ha).mp
    ((mem_maximalIdeal _).mpr hu)
  refine ⟨w.uniformizer⁻¹ * a, ?_, (mul_inv_cancel_left₀ w.uniformizer_ne_zero a).symm⟩
  rcases vanishing with rfl | pos
  · rw [mul_zero]
    exact zero_mem _
  have nz : a ≠ 0 := fun e => pos.ne' (by rw [e, w.ord_zero])
  rw [w.integral_iff_order, w.ord_mul (inv_ne_zero w.uniformizer_ne_zero) nz,
    w.ord_inv, w.ord_uniformizer]
  omega

private theorem integral_test [IsAlgClosed K] [IsCurveOver K F]
    [HasCanonicalLocalResidueKStar K F] (v : Place K F) (f : F)
    (test : ∀ a ∈ v.toValuationSubring, Algebra.trace K v.ResidueField
      (v.localResidue (a * f)) = 0) : f ∈ v.toValuationSubring := by
  by_contra pole
  obtain ⟨k, last, regular⟩ := exists_pow_mul_not_mem v pole
  rw [pow_succ', mul_assoc] at regular
  have zero := (trace_residueField_eq_zero_iff v _).mp
    (test _ (pow_mem v.uniformizer_mem_toValuationSubring k))
  rw [v.localResidue_simplePole _ regular] at zero
  exact residue_ne_zero_of_not_mem v last regular zero

end

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

open AlgebraicCurves.Cohomology.Proofs.SerrePairingTracePullback.AlgebraicCurve in
private theorem projection [IsCurveOver K F']
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K F']
    [Nontrivial Ω[F⁄K]] [∀ w : Place K F', w.DCoordGenerates]
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hsep : SeparableAlong K φ)
    (identity : FibreResidueIdentityAlong φ hφ)
    (v : Place K F) [v.DCoordGenerates] (η : Ω[F'⁄K]) (a : F) :
    Algebra.trace K v.ResidueField
      (v.localResidue (a * v.differentialCoeff (Differential.traceAlong φ η))) =
      ∑ w ∈ Place.fiberAlong φ hφ v,
        Algebra.trace K w.ResidueField (w.localResidue (φ a * w.differentialCoeff η)) := by
  obtain ⟨u, rfl⟩ := exists_eq_smul_pullbackAlong φ hsep v.dCoord_ne_zero η
  let := algebraAlong φ
  have scalar : traceFunAlong φ (φ a * u) = a * Algebra.trace F F' u := by
    change Algebra.trace F F' (a • u) = _
    exact map_smul (Algebra.trace F F') a u
  have sum := (identity v v.dCoord (φ a * u)).symm
  simp only [kaehlerResidueTerm, diagonalHom_apply, v.differentialCoeff_dCoord, mul_one,
    scalar, mul_assoc] at sum
  rw [Differential.traceAlong_smul_pullbackAlong φ hsep]
  simpa only [Place.differentialCoeff_smul, v.differentialCoeff_dCoord, mul_one] using sum

theorem main [IsAlgClosed K]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F)
    {x' : F'} (htr' : Transcendental K x')
    (hfd' : FiniteDimensional ↥(IntermediateField.adjoin K ({x'} : Set F')) F')
    [HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hsep : SeparableAlong K φ)
    (v : Place K F) (η : Ω[F'⁄K]) :
    ((∀ w ∈ Place.fiberAlong φ hφ v, w.IsRegularAt η) →
        v.IsRegularAt (Differential.traceAlong φ η)) ∧
    ((∀ w ∈ Place.fiberAlong φ hφ v, w.HasSimplePoleAt η) →
        v.HasSimplePoleAt (Differential.traceAlong φ η)) ∧
    (∀ r : Place K F' → K,
      (∀ w ∈ Place.fiberAlong φ hφ v, w.HasSimpleResidue η (r w)) →
        v.HasSimpleResidue (Differential.traceAlong φ η)
          (∑ w ∈ Place.fiberAlong φ hφ v, r w)) := by
  have : IsCurveOver K F := isCurveOver_of_transcendental_of_perfectField htr hfd
  have : IsCurveOver K F' := isCurveOver_of_transcendental_of_perfectField htr' hfd'
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional htr hfd
  have : Algebra.EssFiniteType K F' :=
    essFiniteType_of_transcendental_of_finiteDimensional htr' hfd'
  have : ∀ u : Place K F, u.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : ∀ u : Place K F', u.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have identity := fibreResidueIdentityAlong_of_separableAlong_of_dCoordGenerates
    φ hφ (finiteAlong_of_isIntegral φ hφ) hsep
  let T := v.differentialCoeff (Differential.traceAlong φ η)
  have eq : Differential.traceAlong φ η = T • v.dCoord :=
    (v.differentialCoeff_smul_dCoord _).symm
  have transfer (b : F) (above : ∀ w ∈ Place.fiberAlong φ hφ v,
      φ b * w.differentialCoeff η ∈ w.toValuationSubring) :
      b * T ∈ v.toValuationSubring := by
    apply integral_test
    intro a ha
    unfold T
    rw [← mul_assoc, projection φ hφ hsep identity]
    apply Finset.sum_eq_zero
    intro w hw
    have integral : φ a ∈ w.toValuationSubring := by
      change a ∈ (w.restrictAlong φ hφ).toValuationSubring
      rwa [Place.mem_fiberAlong.mp hw]
    rw [map_mul φ, mul_assoc, w.localResidue_of_mem (mul_mem integral (above w hw)), map_zero]
  have simple (above : ∀ w ∈ Place.fiberAlong φ hφ v, w.HasSimplePoleAt η) :
      v.uniformizer * T ∈ v.toValuationSubring := by
    apply transfer
    intro w hw
    obtain ⟨f, mem, expansion⟩ := above w hw
    rw [w.differentialCoeff_unique expansion]
    have pos : 0 < w.ord (φ v.uniformizer) := by
      rw [Place.ord_restrictAlong φ hφ, Place.mem_fiberAlong.mp hw, v.ord_uniformizer, mul_one]
      have bound := Place.one_le_ramificationIndexAlong φ hφ w
      omega
    have integral := w.integral_iff_order.mpr pos.le
    obtain ⟨b, hb, factor⟩ := exists_eq_uniformizer_mul_of_not_isUnit w integral
      (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp
        ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos integral).mpr (.inr pos))))
    rw [factor, mul_comm w.uniformizer, mul_assoc]
    exact mul_mem hb mem
  refine ⟨?_, fun above => ⟨T, simple above, eq⟩, ?_⟩
  · intro above
    refine ⟨T, ?_, eq⟩
    rw [← one_mul T]
    apply transfer
    intro w hw
    obtain ⟨f, hf, expansion⟩ := above w hw
    rwa [map_one, one_mul, w.differentialCoeff_unique expansion]
  · intro r above
    have integral := simple fun w hw => (above w hw).hasSimplePoleAt
    refine ⟨T, eq, (v.hasValue_iff _ _).mpr ⟨integral, eq_algebraMap_of_trace_eq v ?_⟩⟩
    rw [← v.localResidue_simplePole T integral]
    have sum := projection φ hφ hsep identity v η 1
    simp only [map_one, one_mul] at sum
    refine sum.trans (Finset.sum_congr rfl ?_)
    intro w hw
    obtain ⟨f, expansion, value⟩ := above w hw
    rw [w.differentialCoeff_unique expansion, w.localResidue_simplePole _ value.mem,
      value.residue_eq, trace_residueField_algebraMap]

end AlgebraicCurves.Places.Proofs.SimpleResidueTraceSum.AlgebraicCurve.ResTraceAlgClosedProof

namespace AlgebraicCurve.Place

open AlgebraicCurves.Places.Proofs.SimpleResidueTraceSum.AlgebraicCurve.ResTraceAlgClosedProof in
theorem
isRegularAt_and_hasSimplePoleAt_and_hasSimpleResidue_sum_traceAlong_of_separableAlong_of_isAlgClosed
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [IsAlgClosed K]
    {x : F} (htr : Transcendental K x) (hfd : FiniteDimensional ↥(IntermediateField.adjoin K ({x} :
      Set F)) F)
    {x' : F'} (htr' : Transcendental K x') (hfd' : FiniteDimensional ↥(IntermediateField.adjoin K
      ({x'} : Set F')) F')
    [AlgebraicCurve.HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hsep : AlgebraicCurve.SeparableAlong K φ)
    (v : AlgebraicCurve.Place K F) (η : Ω[F'⁄K]) :
    ((∀ w ∈ AlgebraicCurve.Place.fiberAlong φ hφ v, w.IsRegularAt η) →
        v.IsRegularAt (AlgebraicCurve.Differential.traceAlong φ η)) ∧
    ((∀ w ∈ AlgebraicCurve.Place.fiberAlong φ hφ v, w.HasSimplePoleAt η) →
        v.HasSimplePoleAt (AlgebraicCurve.Differential.traceAlong φ η)) ∧
    (∀ r : AlgebraicCurve.Place K F' → K,
      (∀ w ∈ AlgebraicCurve.Place.fiberAlong φ hφ v, w.HasSimpleResidue η (r w)) →
        v.HasSimpleResidue (AlgebraicCurve.Differential.traceAlong φ η)
          (∑ w ∈ AlgebraicCurve.Place.fiberAlong φ hφ v, r w)) := by
  exact main htr hfd htr' hfd' φ hφ hsep v η

end AlgebraicCurve.Place

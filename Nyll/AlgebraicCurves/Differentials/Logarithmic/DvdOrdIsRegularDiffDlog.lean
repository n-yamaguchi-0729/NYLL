/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Logarithmic.DlogMemRegularDifferentials
public import Nyll.AlgebraicCurves.Differentials.Regular.RegularDiffsEqRegularDifferentialsPerfectField
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental

/-! # The residue of a logarithmic differential -/

public section

namespace AlgebraicCurve

open KaehlerDifferential
open AlgebraicCurves.Differentials.Proofs.Dlog_mem_regularDifferentials_of_forall_dvd_ord.P2mWs11R5
open AlgebraicCurves.Differentials.Proofs.RegularDiffs_eq_regularDifferentials_of_perfectField.S33PF

universe u v

/-- Dividing by a power of the chosen uniformizer leaves a local unit. Its logarithmic
derivative contributes no residue, so the residue records the exponent. -/
theorem Place.localResidue_dlog {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalLocalResidueKStar K F] (w : Place K F) [w.DCoordGenerates]
    (g : F) :
    w.localResidue (w.differentialCoeff (dlog K g)) = (w.ord g : w.ResidueField) := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [dlog_zero, w.differentialCoeff_zero, map_zero, w.ord_zero, Int.cast_zero]
  let n := w.ord g
  let t := w.uniformizer
  let u := g / t ^ n
  have ht : t ≠ 0 := w.uniformizer_ne_zero
  have nz := zpow_ne_zero n ht
  have hu : u ≠ 0 := div_ne_zero hg nz
  have unit : w.ord u = 0 := by
    unfold u
    rw [div_eq_mul_inv, w.ord_mul hg (inv_ne_zero nz), w.ord_inv, w.ord_zpow,
      show w.ord t = 1 from w.ord_uniformizer, mul_one, add_neg_cancel]
  have zero : w.localResidue (w.differentialCoeff (dlog K u)) = 0 := by
    rw [dlog, w.differentialCoeff_smul]
    refine w.localResidue_of_mem (mul_mem ?_ (w.differentialCoeff_D_mem_of_mem
      (w.mem_toValuationSubring_of_ord_nonneg unit.ge)))
    exact w.mem_toValuationSubring_of_ord_nonneg (by rw [w.ord_inv, unit, neg_zero])
  have split : dlog K g = dlog K u + n • dlog K t := by
    rw [← dlog_zpow n ht, ← dlog_mul hu nz, div_mul_cancel₀ _ nz]
  rw [split, w.differentialCoeff_add, map_add, zero, zero_add]
  change w.localResidue (w.parameterEquiv.symm (n • dlog K t)) = _
  rw [map_zsmul, map_zsmul]
  have pole : w.parameterEquiv.symm (dlog K t) = t⁻¹ := by
    change w.differentialCoeff (t⁻¹ • w.dCoord) = t⁻¹
    rw [w.differentialCoeff_smul, w.differentialCoeff_dCoord, mul_one]
  rw [pole, show w.localResidue t⁻¹ = 1 from w.gate_localResidue_uniformizer_inv,
    zsmul_eq_mul, mul_one]

theorem dvd_ord_of_isRegularDiff_dlog
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectField K]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {g : F} (hreg : AlgebraicCurve.IsRegularDiff K F (g⁻¹ • D K F g)) :
    ∀ v : AlgebraicCurve.Place K F, (p : ℤ) ∣ v.ord g := by
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_finiteDimensional_adjoin_simple
      (inferInstance : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
  have : ∀ w : Place K F, w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have regular : dlog K g ∈ regularDifferentials K F := by
    change dlog K g ∈ (regularDifferentials K F : Set Ω[F⁄K])
    rw [← regularCarrier]
    exact hreg
  intro w
  have : CharP w.ResidueField p :=
    charP_of_injective_algebraMap (algebraMap K w.ResidueField).injective p
  obtain ⟨a, ha, eq⟩ := mem_regularDifferentials_iff.mp regular w
  apply (CharP.intCast_eq_zero_iff w.ResidueField p _).mp
  rw [← w.localResidue_dlog g, w.differentialCoeff_unique eq]
  exact w.localResidue_of_mem ha

end AlgebraicCurve

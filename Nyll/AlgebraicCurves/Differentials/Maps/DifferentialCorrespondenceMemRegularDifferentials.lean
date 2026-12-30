/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Differentials.Maps.PullbackAlongMemRegularDifferentialsIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffDEqOrdSubOne
public import Nyll.AlgebraicCurves.Places.NormTrace.TraceEqZeroOrNegAddOneLeOrdTrace
public import Nyll.AlgebraicCurves.Places.ValuationRings.PlaceExtension

/-! # Regularity of the trace of a differential

A base parameter has order e on a branch above the base point, so its
differential has order e − 1 in characteristic zero. The trace estimate
for a coefficient of order at least 1 − e gives an integral coefficient.
-/

public section

namespace AlgebraicCurve.Differential

open KaehlerDifferential IntermediateField
open AlgebraicCurves.Places.Proofs.Place_trace_eq_zero_or_neg_add_one_le_ord_trace_of_forall_le_ord

theorem traceAlong_regular {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [CharZero K] (z : L) [FiniteDimensional K⟮z⟯ L]
    (φ : F →ₐ[K] L) (hφ : φ.toRingHom.IsIntegral)
    {η : Ω[L⁄K]} (hη : η ∈ regularDifferentials K L) :
    traceAlong φ η ∈ regularDifferentials K F := by
  have : Algebra.EssFiniteType K L := essFiniteType_of_finiteDimensional_adjoin_simple
    (inferInstance : FiniteDimensional K⟮z⟯ L)
  let : Algebra F L := algebraAlong φ
  have := isScalarTower_along φ
  have : FiniteDimensional F L := finiteAlong_of_isIntegral φ hφ
  have : Algebra.IsAlgebraic K⟮z⟯ L := Algebra.IsAlgebraic.of_finite _ _
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have sep : SeparableAlong K φ := show Algebra.IsSeparable F L from inferInstance
  apply mem_regularDifferentials_iff.mpr
  intro v
  obtain ⟨t, ht, e⟩ := v.exists_ord_eq_one_and_dCoord_eq
  have order (w : Place K L) (above : w.restrict F = v) :
      w.ord (φ t) = w.ramificationIndex F := by
    simpa only [above, ht, mul_one] using! w.ord_restrict (F := F) t
  have nonzero (w : Place K L) (above : w.restrict F = v) : w.ord (φ t) ≠ 0 := by
    rw [order w above]
    exact_mod_cast (w.ramificationIndex_pos (F := F)).ne'
  obtain ⟨u, hu⟩ := Place.exists_comap_eq_toValuationSubring (F' := L) v
  obtain ⟨g, expand⟩ := u.exists_eq_smul_D_of_ord_ne_zero z (nonzero u (Place.ext hu)) η
  refine ⟨Algebra.trace F L g, v.integral_iff_order.mpr ?_, ?_⟩
  · have bound (w : Place K L) (above : w.restrict F = v) :
        -((w.ramificationIndex F : ℤ) * 1) + 1 ≤ w.ord g := by
      have positive : 0 < (w.ramificationIndex F : ℤ) := by
        exact_mod_cast w.ramificationIndex_pos (F := F)
      rcases eq_or_ne g 0 with rfl | ng
      · rw [w.ord_zero, mul_one]
        omega
      have regular : 0 ≤ w.ordDiff η := by
        obtain ⟨b, hb, eq⟩ := mem_regularDifferentials_iff.mp hη w
        rw [eq, w.dCoord_eq, w.ordDiff_eq_ord_diffCoeff z w.ord_uniformizer,
          w.diffCoeff_smul_D_eq_of_ord_eq_one z w.ord_uniformizer]
        exact w.ord_nonneg_of_mem hb
      have nz := nonzero w above
      rw [expand, w.ordDiff_smul z ng (w.D_ne_zero_of_ord_ne_zero z nz),
        w.ordDiff_D_eq_ord_sub_one z nz, order w above] at regular
      rw [mul_one]
      omega
    rcases TraceCeil.shiftedTrace v 1 g bound with zero | lower
    · rw [zero, v.ord_zero]
    · omega
  · rw [expand, ← pullbackAlong_D φ t, traceAlong_smul_pullbackAlong φ sep, e]

theorem correspondence_mem_regularDifferentials
    (K F F' : Type*) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [IsCurveOver K F']
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (φ ψ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hψfin : FiniteAlong K ψ)
    {ω : Ω[F⁄K]} (hω : ω ∈ regularDifferentials K F) :
    Differential.correspondence φ ψ ω ∈ regularDifferentials K F := by
  obtain ⟨x, hx, finite⟩ := hfg
  obtain ⟨hy, finite'⟩ := fg_of_finiteAlong ψ hψfin hx finite
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx finite
  have : Algebra.EssFiniteType K F' :=
    essFiniteType_of_transcendental_of_finiteDimensional hy finite'
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : ∀ w : Place K F', w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  rw [correspondence_apply]
  exact traceAlong_regular (ψ x) φ hφ (pullbackAlong_mem_regularDifferentials_of_isIntegral ψ hψ hω)

end AlgebraicCurve.Differential

module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Basic

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd

/-!
# Regularity as simultaneous integrality of linear coordinates
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Differentials.Proofs.Mem_regularDiffs_iff

noncomputable section
open KaehlerDifferential

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace FF2Tail
open _root_.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero K] (x : F)
  [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]

open _root_.AlgebraicCurves.Places.Proofs
open Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord.AlgebraicCurve.Place

include x in
theorem diffCoeff_add (v : Place K F) {t : F} (ht : v.ord t ≠ 0) (ω₁ ω₂ : Ω[F⁄K]) :
    Place.diffCoeff t (ω₁ + ω₂) = Place.diffCoeff t ω₁ + Place.diffCoeff t ω₂ := by
  apply smul_left_injective F (Place.D_ne_zero_of_ord_ne_zero x v ht)
  dsimp only
  rw [add_smul]
  simp only [Place.diffCoeff_smul_D_of_ord_ne_zero x v ht]

/-- Coefficient of a differential relative to a uniformizer. -/
def localCoordinate (x : F) [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) : Ω[F⁄K] →ₗ[K] F :=
  (coordinateLinearMap x v (v.ord_uniformizer)).restrictScalars K

theorem localCoordinate_injective (v : Place K F) : Function.Injective (localCoordinate x v) :=
  by
    have recover : Function.LeftInverse (fun a : F => a • D K F v.orderUniformizer)
        (localCoordinate x v) := fun ω =>
      Place.diffCoeff_smul_D_of_ord_eq_one x v (v.ord_uniformizer) ω
    exact recover.injective

include x in
theorem min_ordDiff_le_ordDiff_add (v : Place K F) {ω₁ ω₂ : Ω[F⁄K]} (h₁₂ : ω₁ + ω₂ ≠ 0) :
    min (v.ordDiff ω₁) (v.ordDiff ω₂) ≤ v.ordDiff (ω₁ + ω₂) := by
  let L := localCoordinate x v
  have nz : ∀ {ω}, ω ≠ 0 → L ω ≠ 0 :=
    fun {_} h e => h (localCoordinate_injective x v (e.trans (map_zero L).symm))
  change min (v.ord (L ω₁)) (v.ord (L ω₂)) ≤ v.ord (L (ω₁ + ω₂))
  rw [map_add]
  by_cases ha : ω₁ = 0
  · rw [ha, map_zero, zero_add]
    exact min_le_right _ _
  by_cases hb : ω₂ = 0
  · rw [hb, map_zero, add_zero]
    exact min_le_left _ _
  exact v.min_ord_le_ord_add (nz ha) (nz hb) (by rw [← map_add]; exact nz h₁₂)

/-- Differentials whose local coefficients are integral at every place. -/
def integralForms (x : F) [Algebra.IsAlgebraic (IntermediateField.adjoin K
  ({x} : Set F)) F] : Submodule K Ω[F⁄K] :=
  ⨅ v : Place K F, v.integralCoefficients.comap (localCoordinate x v)

theorem integralForms_iff (ω : Ω[F⁄K]) :
    ω ∈ integralForms (K := K) x ↔ IsRegularDiff K F ω := by
  rw [integralForms, Submodule.mem_iInf, isRegularDiff_iff]
  apply forall_congr'
  intro v
  change Place.diffCoeff v.orderUniformizer ω ∈ v.toValuationSubring ↔ _
  exact ⟨v.ord_nonneg_of_mem, v.mem_toValuationSubring_of_ord_nonneg⟩

include x in
theorem isRegularDiff_zero : IsRegularDiff K F (0 : Ω[F⁄K]) :=
  (integralForms_iff (K := K) x _).mp (integralForms (K := K) x).zero_mem

include x in
theorem isRegularDiff_add {ω₁ ω₂ : Ω[F⁄K]} (h₁ : IsRegularDiff K F ω₁) (h₂ : IsRegularDiff K F ω₂) :
    IsRegularDiff K F (ω₁ + ω₂) :=
  (integralForms_iff (K := K) x _).mp ((integralForms (K := K) x).add_mem
    ((integralForms_iff (K := K) x _).mpr h₁) ((integralForms_iff (K := K) x _).mpr h₂))

include x in
theorem isRegularDiff_smul (c : K) {ω : Ω[F⁄K]} (h : IsRegularDiff K F ω) :
    IsRegularDiff K F (c • ω) :=
  (integralForms_iff (K := K) x _).mp ((integralForms (K := K) x).smul_mem c ((integralForms_iff
    (K := K) x _).mpr h))

include x in
theorem mem_regularDiffs_iff (ω : Ω[F⁄K]) : ω ∈ regularDiffs K F ↔ IsRegularDiff K F ω := by
  have carrier : {η : Ω[F⁄K] | IsRegularDiff K F η} = (integralForms (K := K) x : Set Ω[F⁄K]) :=
    Set.ext fun η => (integralForms_iff (K := K) x η).symm
  rw [regularDiffs_eq_span, carrier, Submodule.span_eq, integralForms_iff]

end AlgebraicCurve.FF2Tail

end

theorem _root_.AlgebraicCurve.mem_regularDiffs_iff {K F : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (ω : Ω[F⁄K]) :
    ω ∈ AlgebraicCurve.regularDiffs K F ↔ AlgebraicCurve.IsRegularDiff K F ω :=
  AlgebraicCurve.FF2Tail.mem_regularDiffs_iff x ω
end AlgebraicCurves.Differentials.Proofs.Mem_regularDiffs_iff
end ProofImplementation

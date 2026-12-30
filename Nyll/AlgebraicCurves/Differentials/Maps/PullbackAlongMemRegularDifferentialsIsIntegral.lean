module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-!
# Pullback Along mem regular Differentials of is Integral
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Differentials.Proofs.PullbackAlong_mem_regularDifferentials_of_isIntegral
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

open AlgebraicCurve AlgebraicCurve.Differential KaehlerDifferential

namespace PBRegSol

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_neg_one (v : Place K F) : v.ord (-1 : F) = 0 := by
  simpa only [map_neg, map_one] using v.ord_algebraMap (-1 : K)

theorem exists_D_eq_smul_dCoord [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [∀ w : Place K F, w.DCoordGenerates] (w : Place K F) {g : F} (hg : g ∈ w.toValuationSubring) :
    ∃ c ∈ w.toValuationSubring, D K F g = c • w.dCoord := by
  exact ⟨w.differentialCoeff (D K F g), w.differentialCoeff_D_mem_of_mem hg,
    (w.differentialCoeff_smul_dCoord _).symm⟩

end PBRegSol

open PBRegSol in
theorem _root_.AlgebraicCurve.pullbackAlong_mem_regularDifferentials_of_isIntegral
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [PerfectField K] [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K F']
      [Algebra.EssFiniteType K F']
    [∀ v : AlgebraicCurve.Place K F, v.DCoordGenerates] [∀ w : AlgebraicCurve.Place K F',
      w.DCoordGenerates]
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    {ω : Ω[F⁄K]} (hω : ω ∈ AlgebraicCurve.regularDifferentials K F) :
    AlgebraicCurve.Differential.pullbackAlong φ ω ∈ AlgebraicCurve.regularDifferentials K F' := by
  apply mem_regularDifferentials_iff.mpr
  intro w
  let v := w.restrictAlong φ hφ
  obtain ⟨a, ha, eq⟩ := (mem_regularDifferentials_iff.mp hω) v
  have integral : φ v.uniformizer ∈ w.toValuationSubring := by
    change v.uniformizer ∈ v.toValuationSubring
    exact v.mem_toValuationSubring_of_ord_nonneg (by rw [v.ord_uniformizer]; exact zero_le_one)
  have coeff : φ a ∈ w.toValuationSubring := ha
  obtain ⟨b, hb, db⟩ := exists_D_eq_smul_dCoord w integral
  refine ⟨φ a * b, mul_mem coeff hb, ?_⟩
  rw [eq, pullbackAlong_smul, v.dCoord_eq, pullbackAlong_D, db, mul_smul]

end AlgebraicCurves.Differentials.Proofs.PullbackAlong_mem_regularDifferentials_of_isIntegral
end ProofImplementation

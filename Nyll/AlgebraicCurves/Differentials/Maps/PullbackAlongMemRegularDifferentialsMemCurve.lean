module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular

public import Nyll.AlgebraicCurves.Differentials.Maps.PullbackAlongMemRegularDifferentialsMemAlgEquiv

/-!
# Preservation of regular forms by automorphisms
-/

public section

namespace AlgebraicCurves.Differentials.Proofs
namespace PullbackAlong_mem_regularDifferentials_of_mem_of_isCurveOver

open AlgebraicCurve
open scoped Pointwise

namespace RegPull

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_inv_smul_iff (w : F ≃ₐ[K] F) (v : Place K F) (f : F) :
    f ∈ (w⁻¹ • v).toValuationSubring ↔ w f ∈ v.toValuationSubring := by
  constructor
  · intro h
    have transport := ValuationSubring.smul_mem_pointwise_smul w f
      (w⁻¹ • v).toValuationSubring h
    rw [← Place.smul_toValuationSubring, smul_inv_smul, AlgEquiv.smul_def] at transport
    exact transport
  · intro h
    have transport := ValuationSubring.smul_mem_pointwise_smul w⁻¹ (w • f)
      v.toValuationSubring h
    rw [inv_smul_smul, ← Place.smul_toValuationSubring] at transport
    exact transport

theorem exists_mem_D_eq_smul_dCoord [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [∀ w : Place K F, w.DCoordGenerates] (v : Place K F) {g : F} (hg : g ∈ v.toValuationSubring) :
    ∃ c ∈ v.toValuationSubring, KaehlerDifferential.D K F g = c • v.dCoord :=
  ⟨_, v.differentialCoeff_D_mem_of_mem hg, (v.differentialCoeff_smul_dCoord _).symm⟩

theorem main [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [∀ v : Place K F, v.DCoordGenerates]
    (w : F ≃ₐ[K] F) {ω : Ω[F⁄K]} (hω : ω ∈ regularDifferentials K F) :
    Differential.pullbackAlong (w : F →ₐ[K] F) ω ∈ regularDifferentials K F :=
  pullbackAlong_mem_regularDifferentials_of_mem_of_algEquiv w ω hω

end RegPull

theorem _root_.AlgebraicCurve.pullbackAlong_mem_regularDifferentials_of_mem_of_isCurveOver
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F]
    [∀ v : AlgebraicCurve.Place K F, v.DCoordGenerates]
    (w : F ≃ₐ[K] F) {ω : Ω[F⁄K]} (hω : ω ∈ AlgebraicCurve.regularDifferentials K F) :
    AlgebraicCurve.Differential.pullbackAlong (w : F →ₐ[K] F) ω ∈
      AlgebraicCurve.regularDifferentials K F :=
  RegPull.main w hω

end PullbackAlong_mem_regularDifferentials_of_mem_of_isCurveOver
end AlgebraicCurves.Differentials.Proofs

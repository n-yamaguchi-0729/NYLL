/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.GenusRiemannIndexCurve
public import Nyll.AlgebraicCurves.Cohomology.LinearEquivAdeleSpaceQuotH1

import Nyll.AlgebraicCurves.Cohomology.FiniteH1GenusReached

/-! # Evaluation on representatives of the first cohomology quotient -/

public section

namespace AlgebraicCurve

theorem dualH1_comparison {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (D : Divisor K F) :
    ∃ e : Module.Dual K (H1 D) ≃ₗ[K] ↥(omegaSpace (K := K) (F := F) D),
        ∀ (φ : Module.Dual K (H1 D)) (a : ↥(adeleSpace K F))
          (ha : (a : Place K F → F) ∈ repartitions K F),
          (e φ : Module.Dual K ↥(adeleSpace K F)) a
            = φ (Submodule.Quotient.mk ⟨(a : Place K F → F), ha⟩) := by
  obtain ⟨q, rep⟩ := exists_linearEquiv_adeleSpaceQuot_H1 D
  let correspondence := Submodule.dualQuotEquivDualAnnihilator (adeleBddPrincipal K F D)
  exact ⟨q.dualMap.trans correspondence, fun φ a ha => congrArg φ (rep a ha)⟩

theorem finite_H1_and_exists_linearEquiv_dual_H1_omegaSpace {K : Type*} {F : Type*} [Field K]
  [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (hC : ConstantsAreBase K F) (D : Divisor K F) :
    Module.Finite K (H1 D) ∧
      ∃ e : Module.Dual K (H1 D) ≃ₗ[K] ↥(omegaSpace (K := K) (F := F) D),
        ∀ (φ : Module.Dual K (H1 D)) (a : ↥(adeleSpace K F))
          (ha : (a : Place K F → F) ∈ repartitions K F),
          (e φ : Module.Dual K ↥(adeleSpace K F)) a
            = φ (Submodule.Quotient.mk ⟨(a : Place K F → F), ha⟩) := by
  obtain ⟨places, finite, γ, E, attained⟩ := stichtenothGenusExists_of_isCurveOver hC
  exact ⟨finite_H1_of_genusReached attained D, dualH1_comparison D⟩

end AlgebraicCurve

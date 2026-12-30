/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.NormTrace.EvalAtTraceEqSumFiber
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Basic

/-! # Reduction of the trace along an embedding of function fields -/

@[expose] public section

namespace AlgebraicCurve.Place

private theorem evalAt_zero_of_algebraMap {k L : Type*} [Field k] [Field L] [Algebra k L]
    (z : Place k L) : z.evalAt 0 = 0 := by
  simpa only [map_zero] using z.evalAt_algebraMap (0 : k)

private theorem rational_of_algClosed {k L : Type*} [Field k] [Field L] [Algebra k L]
    [IsAlgClosed k] [IsCurveOver k L] (z : Place k L) : z.IsRational := by
  have : Module.Finite k z.ResidueField := IsCurveOver.finiteResidue z
  have : Algebra.IsIntegral k z.ResidueField := Algebra.IsIntegral.of_finite k _
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.surjective

/-- The trace of an element integral at all places in the fibre is integral at the base place.
Its evaluation is the sum of the fibre evaluations weighted by the ramification indices. -/
theorem mem_and_evalAt_trace_eq_sum_ramificationIndexAlong_smul_evalAt
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsAlgClosed k]
    [IsCurveOver k F] [IsCurveOver k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong k φ) (hsep : SeparableAlong
      k φ)
    (x : Place k F) (S : Finset (Place k F')) (hS : ∀ y : Place k F', y ∈ S ↔ y.restrictAlong φ hφ
      = x)
    (g : F') (hg : ∀ y ∈ S, g ∈ y.toValuationSubring) :
    let := AlgebraicCurve.algebraAlong φ
    Algebra.trace F F' g ∈ x.toValuationSubring ∧
      x.evalAt (Algebra.trace F F' g) = ∑ y ∈ S, ((Place.ramificationIndexAlong φ y : ℕ) : k) •
        y.evalAt g := by
  intro alongAlgebra
  classical
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have : FiniteDimensional F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  have : HasPrincipalDivisors k F' := IsCurveOver.hasPrincipalDivisors
  rcases eq_or_ne g 0 with rfl | hg₀
  · exact ⟨by simpa only [map_zero] using (zero_mem x.toValuationSubring),
      by simp only [map_zero, evalAt_zero_of_algebraMap, smul_zero, Finset.sum_const_zero]⟩
  have hmembership (y : Place k F') : y ∈ x.fiber F' ↔ y ∈ S :=
    Place.mem_fiberAlong.trans (hS y).symm
  obtain ⟨hIntegral, hTrace⟩ := x.mem_and_evalAt_trace_eq_sum_fiber
    (rational_of_algClosed x) (fun y _ => rational_of_algClosed y) g hg₀
    (fun y hy => y.ord_nonneg_of_mem (hg y ((hmembership y).mp hy)))
  refine ⟨hIntegral, hTrace.trans ?_⟩
  exact Finset.sum_congr (Finset.ext hmembership) fun y _ =>
    (Nat.cast_smul_eq_nsmul k (y.ramificationIndex F) (y.evalAt g)).symm

end AlgebraicCurve.Place

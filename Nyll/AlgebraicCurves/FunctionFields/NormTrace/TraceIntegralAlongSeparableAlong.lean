/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import StacksFrontier.RingTheory.Trace.CokernelAnnihilation

/-!
# Integrality of traces along a field embedding
-/

@[expose] public section

namespace AlgebraicCurve

/-- The trace of an element integral at every extending place is integral at the base place. -/
theorem traceIntegralAlong_of_separableAlong {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ) : TraceIntegralAlong φ hφ := by
  intro v f hf
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  have : FiniteDimensional F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  obtain ⟨c, hc⟩ := v.exists_integralClosureAt_of_forall_mem (F' := F') hf
  rw [traceFunAlong_apply, ← hc]
  change Algebra.trace F F' (c : F') ∈ v.toValuationSubring
  rw [← Stacks.Trace.algebraMap_integralTrace v.toValuationSubring F c]
  exact (Stacks.Trace.integralTrace v.toValuationSubring F (L := F') c).property

end AlgebraicCurve

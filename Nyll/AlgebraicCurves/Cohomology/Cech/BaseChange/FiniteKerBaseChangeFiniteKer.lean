/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Nyll.SchemeTheory.RingTheory.MumfordTruncation
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveKerMapBaseChange

/-! # Embedding the base-changed kernel in a finite module -/

public section

universe u

namespace TwoChartCech

open scoped TensorProduct

theorem finite_ker_baseChange_of_finite_ker_of_finite_coker
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)]
    (A : Type u) [CommRing A] [Algebra R A] [IsNoetherianRing A] :
    Module.Finite A (LinearMap.ker (d.baseChange A)) := by
  let e := LinearEquiv.ofBijective _ (Mumford.bijective_kerMapBaseChange d A)
  let i := (LinearMap.ker ((Mumford.dK d).baseChange A)).subtype
  have := Mumford.finite_K0 d
  have : IsNoetherian A (A ⊗[R] ↥(Mumford.K0 d)) :=
    isNoetherian_of_isNoetherianRing_of_finite A _
  exact Module.Finite.of_injective (i.comp e.symm.toLinearMap)
    ((LinearMap.ker ((Mumford.dK d).baseChange A)).subtype_injective.comp e.symm.injective)

end TwoChartCech

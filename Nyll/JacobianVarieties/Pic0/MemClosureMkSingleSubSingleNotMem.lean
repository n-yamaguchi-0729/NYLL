/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.JacobianVarieties.Pic0.MkEqNotMemSupport

/-! # Pointed generators of Picard classes with prescribed avoidance -/

public section

namespace AlgebraicCurve.Pic0

theorem mem_closure_mk_single_sub_single_of_notMem
    {K : Type*} [Field K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (S : Finset (Place K F)) (V₀ : Place K F) (x : Pic0 K F) :
    x ∈ AddSubgroup.closure
      {y : Pic0 K F | ∃ (V : Place K F) (_ : V ∉ S)
        (h : Finsupp.single V (1 : ℤ) - Finsupp.single V₀ 1 ∈ Divisor.degZero (K := K) (F := F)),
        y = Pic0.mk ⟨Finsupp.single V (1 : ℤ) - Finsupp.single V₀ 1, h⟩} := by
  classical
  obtain ⟨D, rfl, avoid⟩ := exists_mk_eq_forall_notMem_support x S
  let split := normalizeAt V₀ (IsCurveOver.deg_eq_one_of_isAlgClosed V₀)
  let project := (QuotientAddGroup.mk' (degreeRelations K F)).comp split
  have fixed : mk D = project D.val := by
    refine congrArg mk (Subtype.ext ?_)
    change D.val = D.val - Divisor.degree D.val • Finsupp.single V₀ (1 : ℤ)
    rw [Divisor.mem_degZero.mp D.property, zero_smul, sub_zero]
  rw [fixed]
  rw [← Finsupp.sum_single D.val, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun v hv => ?_
  rw [← Finsupp.smul_single_one v (D.val v), map_zsmul]
  apply AddSubgroup.zsmul_mem
  have coeff : (split (Finsupp.single v 1)).val =
      Finsupp.single v (1 : ℤ) - Finsupp.single V₀ 1 := by
    change Finsupp.single v (1 : ℤ) -
        Divisor.degree (Finsupp.single v (1 : ℤ)) • Finsupp.single V₀ 1 = _
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
      one_mul, one_smul]
  have inKernel := (split (Finsupp.single v 1)).property
  rw [coeff] at inKernel
  exact AddSubgroup.subset_closure
    ⟨v, avoid v hv, inKernel, congrArg mk (Subtype.ext coeff)⟩

end AlgebraicCurve.Pic0

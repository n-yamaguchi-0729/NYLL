/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Maps.MapSupport
public import Nyll.AlgebraicCurves.Places.Restriction.PairwiseDisjointFiber
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Divisors.Maps.EvaluationMaps
import Nyll.SchemeTheory.RingTheory.NormIdentities
import StacksFrontier.RingTheory.TensorProduct.PurelyInseparableKernel
import StacksFrontier.RingTheory.Norm.BaseChangeProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Evaluation in a purely inseparable extension

In the tensor square the two copies of a function differ by a nilpotent.
Base change of the norm thus computes the power needed at a point divisor.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Divisor_evalFun_pullback_of_isPurelyInseparable

open _root_.AlgebraicCurve

namespace Ws47
namespace EVPI

section PI
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsPurelyInseparable F E]

open scoped TensorProduct

theorem algebraMap_norm_eq_pow_finrank (x : E) :
    algebraMap F E (Algebra.norm F x) = x ^ Module.finrank F E := by
  have nil : IsNilpotent ((1 : E) ⊗ₜ[F] x - algebraMap E (E ⊗[F] E) x) := by
    apply Stacks.PurelyInseparable.isNilpotent_mem_ker_lmul' (k := F) (k' := E)
    apply RingHom.mem_ker.mpr
    change Algebra.TensorProduct.lmul' F ((1 : E) ⊗ₜ[F] x - x ⊗ₜ[F] (1 : E)) = 0
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      one_mul, mul_one, sub_self]
  rw [← Stacks.Norm.norm_tmul_one (A := E),
    Algebra.norm_eq_pow_finrank_of_isNilpotent_sub_algebraMap nil, Module.finrank_baseChange]

theorem exists_algebraMap_eq_pow_finrank (x : E) : ∃ y : F, algebraMap F E y = x ^ Module.finrank F
  E :=
  ⟨Algebra.norm F x, algebraMap_norm_eq_pow_finrank x⟩

end PI

section Places
variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
  [IsScalarTower K F F'] [FiniteDimensional F F']

omit [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] in
theorem evalAt_pow (w : Place K F') (hw : w.IsRational) {f : F'} (hf : f ∈ w.toValuationSubring) (n
  : ℕ) :
    w.evalAt (f ^ n) = w.evalAt f ^ n := by
  let a : w.toValuationSubring := ⟨f, hf⟩
  have power : w.evalAt ((a ^ n : w.toValuationSubring) : F') = w.evalAt f ^ n :=
    map_pow (w.regularEvaluation hw) a n
  rw [SubmonoidClass.coe_pow] at power
  exact power

variable [IsPurelyInseparable F F']

theorem restrict_injective : Function.Injective fun w : Place K F' => w.restrict F := by
  have detect (w : Place K F') (x : F') :
      x ∈ w.toValuationSubring ↔ 0 ≤ (w.restrict F).ord (Algebra.norm F x) := by
    have index : 0 < (w.ramificationIndex F : ℤ) :=
      Int.natCast_pos.mpr (w.ramificationIndex_pos (F := F))
    have rank : 0 < (Module.finrank F F' : ℤ) := Int.natCast_pos.mpr Module.finrank_pos
    rw [← mul_nonneg_iff_of_pos_left index, ← w.ord_restrict,
      algebraMap_norm_eq_pow_finrank, ← zpow_natCast, w.ord_zpow, mul_nonneg_iff_of_pos_left rank,
      w.integral_iff_order]
  intro w u same
  change w.restrict F = u.restrict F at same
  apply Place.ext
  apply SetLike.ext
  intro x
  rw [detect w x, detect u x, same]

end Places

end Ws47.EVPI

open Ws47.EVPI in
theorem _root_.AlgebraicCurve.Divisor.evalFun_pullback_of_isPurelyInseparable {K F F' : Type*}
  [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [IsPurelyInseparable F F'] [HasPrincipalDivisors K F']
  [FundamentalIdentity K F F'] {f : F'} (hf : f ≠ 0) (E : Divisor K F) (hrat : ∀ v ∈ E.support,
  Place.IsRational v) (hratw : ∀ v ∈ E.support, ∀ w ∈ v.fiber F', Place.IsRational w) (hord : ∀ v ∈
  E.support, ∀ w ∈ v.fiber F', w.ord f = 0) : Divisor.evalFun f (Divisor.pullback F' E) =
  Divisor.evalFun (Algebra.norm F f) E := by
  classical
  have point (v : Place K F) (hv : v ∈ E.support) :
      ∃ w ∈ v.fiber F', Divisor.pullback F' (Finsupp.single v 1) =
        Finsupp.single w (Module.finrank F F' : ℤ) := by
    have balance := FundamentalIdentity.sum_ramificationIndex_mul_deg (F' := F') v
    rw [v.isRational_iff_deg_eq_one.mp (hrat v hv), Nat.cast_one, mul_one] at balance
    have rank : (Module.finrank F F' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Module.finrank_pos.ne'
    have nz : ∑ w ∈ v.fiber F', (w.ramificationIndex F : ℤ) * (w.deg : ℤ) ≠ 0 := by
      rw [balance]
      exact rank
    obtain ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have unique : v.fiber F' = {w} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hw, fun u hu => ?_⟩
      exact restrict_injective (K := K) (F := F) (F' := F')
        ((Place.mem_fiber.mp hu).trans (Place.mem_fiber.mp hw).symm)
    rw [unique, Finset.sum_singleton, w.isRational_iff_deg_eq_one.mp (hratw v hv w hw),
      Nat.cast_one, mul_one] at balance
    refine ⟨w, hw, ?_⟩
    rw [Divisor.pullback_single, unique, Finset.sum_singleton, one_mul, balance]
  apply Divisor.evalFun_map_on_points (Divisor.pullback F') E f (Algebra.norm F f)
  · intro v hv u hu
    obtain ⟨w, hw, eq⟩ := point v hv
    rw [eq] at hu
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
    exact w.evalAt_ne_zero (hratw v hv w hw) hf (hord v hv w hw)
  · intro v hv
    obtain ⟨w, hw, eq⟩ := point v hv
    have regular := w.mem_of_ord_nonneg hf (hord v hv w hw).ge
    have normReg : algebraMap F F' (Algebra.norm F f) ∈ w.toValuationSubring := by
      rw [algebraMap_norm_eq_pow_finrank]
      exact pow_mem regular _
    rw [eq, Divisor.evalFun_single, zpow_natCast, ← evalAt_pow w (hratw v hv w hw) regular]
    have rest := Place.mem_fiber.mp hw
    have rat : (w.restrict F).IsRational := rest.symm ▸ hrat v hv
    have value := (w.evalAt_algebraMap_eq_evalAt_restrict rat
      ((w.mem_restrict_iff (F := F)).mpr normReg)).symm
    rw [rest, algebraMap_norm_eq_pow_finrank] at value
    exact value.symm

end AlgebraicCurves.Divisors.Proofs.Divisor_evalFun_pullback_of_isPurelyInseparable
end ProofImplementation

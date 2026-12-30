/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Valuation.LocalSubring
import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.PrimitiveNormalization

/-! # A common denominator for integrality in valuation rings -/

@[expose] public section

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem Algebra.exists_adjoin_ne_zero_mul_forall_valuationSubring_mem
    {L : Type*} [Field L] {F : Type*} [Field F] [Algebra L F]
    (f : F) [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    (z : F) :
    ∃ q₀ : Algebra.adjoin L ({f} : Set F), q₀ ≠ 0 ∧
      ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → (q₀ : F) * z ∈ V := by
  classical
  let Lf : Subalgebra L F := Algebra.adjoin L ({f} : Set F)
  let Kf : IntermediateField L F := IntermediateField.adjoin L ({f} : Set F)
  obtain ⟨m, hm⟩ :=
    (_root_.IsIntegral.of_finite (R := Kf) z).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors Lf)
  refine ⟨m, mem_nonZeroDivisors_iff_ne_zero.mp m.property, fun V hL hfV => ?_⟩
  have hle : Lf.toSubring ≤ V.toSubring := by
    change (Algebra.adjoin L ({f} : Set F)).toSubring ≤ _
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    exact Set.union_subset (Set.range_subset_iff.mpr hL) (Set.singleton_subset_iff.mpr hfV)
  let : Algebra Lf V := ((algebraMap Lf F).codRestrict V.toSubring
    (fun a ↦ hle a.property)).toAlgebra
  let : IsScalarTower Lf V F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change m • z ∈ V
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring (hm.tower_top (A := V))

/-- Normalize an integral denominator without changing integrality over the constant field. -/
theorem ValuationSubring.exists_polynomial_map_residue_ne_zero_eval_mul_mem
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    (f : F) [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    (z : F) :
    ∃ q : Polynomial A, (q.map (IsLocalRing.residue A)) ≠ 0 ∧
      ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V →
        (Polynomial.eval₂ ((algebraMap L F).comp A.subtype) f q) * z ∈ V := by
  obtain ⟨u, hu, hmul⟩ :=
    Algebra.exists_adjoin_ne_zero_mul_forall_valuationSubring_mem (L := L) f z
  have hrange : (u : F) ∈ (Polynomial.aeval (R := L) f).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact u.property
  obtain ⟨P, hP⟩ := hrange
  change Polynomial.aeval f P = (u : F) at hP
  have hP0 : P ≠ 0 := by
    intro h
    apply hu
    apply Subtype.ext
    change (u : F) = 0
    simpa only [h, map_zero] using hP.symm
  obtain ⟨q, c, _, hmap, hbar⟩ :=
    A.exists_map_subtype_eq_C_inv_mul_and_map_residue_ne_zero P hP0
  refine ⟨q, hbar, fun V hL hfV => ?_⟩
  have heval : Polynomial.eval₂ ((algebraMap L F).comp A.subtype) f q =
      Polynomial.aeval f (q.map A.subtype) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [heval, hmap, map_mul, Polynomial.aeval_C, hP, mul_assoc]
  exact V.mul_mem _ _ (hL c⁻¹) (hmul V hL hfV)

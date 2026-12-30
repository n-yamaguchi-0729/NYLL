/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic

import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Places induced by an additive order

Encode an infinite order as the zero value. The discrete valuation ring
gives a normalized order. Comparing on a uniformizer determines the scale
since equivalent valuations agree on which elements are units.
-/

public section

namespace AlgebraicCurves.Places.Proofs.Place_exists_of_orderMap

open WithZero AlgebraicCurve

private noncomputable def size : WithTop ℤ → ℤᵐ⁰ :=
  fun m => WithTop.recTopCoe (0 : ℤᵐ⁰) (fun n : ℤ => exp (-n)) m

private theorem size_mul (m n : WithTop ℤ) : size (m + n) = size m * size n := by
  induction m with
  | top => rw [top_add, show size ⊤ = 0 from rfl, zero_mul]
  | coe m =>
    induction n with
    | top => rw [add_top, show size ⊤ = 0 from rfl, mul_zero]
    | coe n =>
      rw [← WithTop.coe_add]
      exact (congrArg exp (neg_add m n)).trans (exp_add _ _)

private theorem size_antitone : Antitone size := by
  intro a b le
  induction b with
  | top => exact zero_le
  | coe b =>
    induction a with
    | top => exact (WithTop.not_top_le_coe b le).elim
    | coe a => exact exp_le_exp.mpr (neg_le_neg (WithTop.coe_le_coe.mp le))

private theorem size_bound (m : WithTop ℤ) : size m ≤ 1 ↔ 0 ≤ m := by
  induction m with
  | top => exact iff_of_true zero_le le_top
  | coe m =>
    change exp (-m) ≤ 1 ↔ _
    rw [← exp_zero, exp_le_exp, neg_nonpos, ← WithTop.coe_zero, WithTop.coe_le_coe]

private theorem scale {K F : Type*} [Field K] [Field F] [Algebra K F]
    (P : Place K F) (v : Valuation F ℤᵐ⁰) (same : P.toValuationSubring = v.valuationSubring) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : F, x ≠ 0 → v x = exp (-(e * P.ord x : ℤ)) := by
  have compare : P.adicValuation.IsEquiv v :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mpr (P.adicValuation_valuationSubring.trans same)
  obtain ⟨π, prime⟩ := IsDiscreteValuationRing.exists_irreducible P.toValuationSubring
  have small : v (π : F) < 1 := by
    apply compare.lt_one_iff_lt_one.mp
    rw [P.adicValuation_coe_irreducible prime, ← exp_zero, exp_lt_exp]
    exact neg_lt_zero.mpr zero_lt_one
  have nz : v (π : F) ≠ 0 :=
    (Valuation.ne_zero_iff v).mpr fun h => prime.ne_zero (Subtype.ext h)
  let d := -log (v (π : F))
  have value : v (π : F) = exp (-d) := by
    unfold d
    rw [neg_neg, exp_log nz]
  have pos : 0 < d := by
    rw [value, ← exp_zero, exp_lt_exp, neg_lt_zero] at small
    exact small
  refine ⟨d.toNat, by omega, fun x hx => ?_⟩
  obtain ⟨u, factor⟩ := P.exists_unit_mul_zpow hx prime
  have unit : v ((u : P.toValuationSubring) : F) = 1 :=
    compare.eq_one_iff_eq_one.mp ((P.adicValuation_coe_eq_one_iff _).mpr u.isUnit)
  calc
    v x = v ((u : P.toValuationSubring) : F) * v ((π : F) ^ P.ord x) :=
      (congrArg v factor).trans (map_mul v _ _)
    _ = _ := by
      rw [unit, one_mul, map_zpow₀, value, ← exp_zsmul, zsmul_eq_mul, mul_neg,
        Int.toNat_of_nonneg pos.le, mul_comm, Int.cast_id]

theorem _root_.AlgebraicCurve.Place.exists_of_orderMap {K F : Type*} [Field K] [Field F] [Algebra K
  F]
    (μ : F → WithTop ℤ) (h_top : ∀ x, μ x = ⊤ ↔ x = 0)
    (h_mul : ∀ x y, μ (x * y) = μ x + μ y) (h_add : ∀ x y, min (μ x) (μ y) ≤ μ (x + y))
    (h_const : ∀ c : K, c ≠ 0 → μ (algebraMap K F c) = 0) (h_nontriv : ∃ x, 0 < μ x ∧ μ x ≠ ⊤) :
    ∃ (P : AlgebraicCurve.Place K F) (e : ℕ), 0 < e ∧
      (∀ x, x ∈ P.toValuationSubring ↔ 0 ≤ μ x) ∧
      ∀ x, x ≠ 0 → μ x = (((e : ℤ) * P.ord x : ℤ) : WithTop ℤ) := by
  have one : μ 1 = 0 := by simpa only [map_one] using h_const 1 one_ne_zero
  let v : Valuation F ℤᵐ⁰ :=
    { toFun := size ∘ μ
      map_zero' := congrArg size ((h_top 0).mpr rfl)
      map_one' := by
        change size (μ 1) = 1
        rw [one, ← WithTop.coe_zero]
        exact (congrArg exp (neg_zero : -(0 : ℤ) = 0)).trans exp_zero
      map_mul' := fun x y => (congrArg size (h_mul x y)).trans (size_mul _ _)
      map_add_le_max' := fun x y => by
        apply (size_antitone (h_add x y)).trans
        rcases le_total (μ x) (μ y) with le | le
        · rw [min_eq_left le]
          exact le_max_left _ _
        · rw [min_eq_right le]
          exact le_max_right _ _ }
  have mem (x : F) : x ∈ v.valuationSubring ↔ 0 ≤ μ x :=
    (Valuation.mem_valuationSubring_iff _ _).trans (size_bound (μ x))
  have constants (a : K) : algebraMap K F a ∈ v.valuationSubring := by
    rcases eq_or_ne a 0 with rfl | nz
    · rw [map_zero]
      exact zero_mem _
    · exact (mem _).mpr (h_const a nz).ge
  have proper : v.valuationSubring ≠ ⊤ := by
    obtain ⟨t, pos, finite⟩ := h_nontriv
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp finite
    rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at pos
    have value : v t = exp (-m) := congrArg size hm.symm
    rw [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    exact ⟨t, value.trans_ne exp_ne_zero, value.trans_ne
      (show exp (-m) < 1 by rw [← exp_zero, exp_lt_exp, neg_lt_zero]; exact pos).ne⟩
  let P : Place K F := ⟨v.valuationSubring, constants, proper, Place.principal_of_discrete v proper⟩
  obtain ⟨e, pos, values⟩ := scale P v rfl
  refine ⟨P, e, pos, mem, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ((h_top x).not.mpr hx)
  have value : exp (-m) = v x := congrArg size hm
  have eq := neg_injective (exp_injective (value.trans (values x hx)))
  exact hm.symm.trans (congrArg (fun a : ℤ => (a : WithTop ℤ)) eq)

end AlgebraicCurves.Places.Proofs.Place_exists_of_orderMap

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.CanonicalLocalResidueDataKResDifferentialCoeffDMulInvEqOne
public import Nyll.AlgebraicCurves.Places.Differentials.CanonicalLocalResidueDataKResDifferentialCoeffDMulPowInvEqZero
import Nyll.AlgebraicCurves.Places.ValuationRings.OrdEqNegLogValuationSubringEq

/-! # Laurent coefficients and the local residue

The chart pulls back the normalized Laurent valuation. Removing its lowest
possible term at each step reduces the residue identity to a single pole
and the vanishing of the residue on integral elements.
-/

public section

namespace AlgebraicCurves.Places.Proofs.PlaceResidueCoefficient
namespace ResFFProof

open HahnSeries AlgebraicCurve AlgebraicCurve.Place.CanonicalLocalResidueDataK
open scoped WithZero

variable {K : Type*} [Field K]

theorem single_one_one_zpow (n : ℤ) : (single 1 (1 : K) : LaurentSeries K) ^ n = single n 1 := by
  rw [← RatFunc.single_zpow]

theorem mem_range_ofPowerSeries_iff (y : LaurentSeries K) :
    y ∈ (ofPowerSeries ℤ K).range ↔ ∀ j : ℤ, j < 0 → y.coeff j = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mp
    rw [neg_zero, WithZero.exp_zero]
    exact (PowerSeries.idealX K).valuation_le_one p
  · intro vanishing
    have bound : 0 ≤ y.order := by
      by_contra! neg
      have zero := HahnSeries.coeff_order_eq_zero.mp (vanishing _ neg)
      rw [zero, HahnSeries.order_zero] at neg
      exact lt_irrefl _ neg
    exact ⟨PowerSeries.X ^ y.order.toNat * y.powerSeriesPart,
      LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg bound)⟩

theorem exists_coeff_eq_zero_of_lt (x : LaurentSeries K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ j : ℤ, j < -(N : ℤ) → x.coeff j = 0 := by
  refine ⟨x.order.natAbs + 1, Nat.succ_pos _, ?_⟩
  intro j bound
  apply HahnSeries.coeff_eq_zero_of_lt_order
  omega

theorem inv_mem_range_ofPowerSeries {p : PowerSeries K} (hp : PowerSeries.constantCoeff p ≠ 0) :
    ((ofPowerSeries ℤ K p : LaurentSeries K))⁻¹ ∈ (ofPowerSeries ℤ K).range := by
  obtain ⟨u, rfl⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hp)
  exact ⟨(↑(u⁻¹) : PowerSeries K), eq_inv_of_mul_eq_one_left
    (by rw [← map_mul, Units.inv_mul, map_one])⟩

theorem exists_eq_single_one_mul {p : PowerSeries K} (hp : PowerSeries.constantCoeff p = 0) :
    ∃ q : PowerSeries K, (ofPowerSeries ℤ K p : LaurentSeries K) = single 1 1 * ofPowerSeries ℤ K
      q := by
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hp
  exact ⟨q, (congrArg (ofPowerSeries ℤ K) hq).trans
    ((map_mul (ofPowerSeries ℤ K) _ _).trans
      (congrArg (· * ofPowerSeries ℤ K q) HahnSeries.ofPowerSeries_X))⟩

variable {F : Type*} [Field F] [Algebra K F]

theorem zpow_mem_of_nonneg (v : Place K F) {x : F} (hx : x ∈ v.toValuationSubring) {m : ℤ} (hm : 0
  ≤ m) :
    x ^ m ∈ v.toValuationSubring := by
  apply v.integral_iff_order.mpr
  rw [v.ord_zpow]
  exact mul_nonneg hm (v.ord_nonneg_of_mem hx)

theorem coe_unit_mul_coe_unit_inv (v : Place K F) (u : v.toValuationSubringˣ) :
    ((u : v.toValuationSubring) : F) * (((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring) :
      F) = 1 := by
  exact congrArg (fun a : v.toValuationSubring => (a : F)) u.mul_inv

theorem ord_pos_of_inv_not_mem (v : Place K F) {x : F} (hx : x ≠ 0) (hinv : x⁻¹ ∉
  v.toValuationSubring) :
    1 ≤ v.ord x := by
  have h := mt (v.mem_iff_ord_nonneg (inv_ne_zero hx)).mpr hinv
  rw [v.ord_inv, not_le, neg_lt_zero] at h
  exact h

theorem ord_eq_one_of_chart (v : Place K F)
    (Λ : F →+* LaurentSeries K)
    (hΛv : ∀ f : F, f ∈ v.toValuationSubring ↔ Λ f ∈ (ofPowerSeries ℤ K).range)
    {t₀ : F} (ht₀ : Λ t₀ = single 1 1) :
    t₀ ∈ v.toValuationSubring ∧ t₀ ≠ 0 ∧ v.ord t₀ = 1 := by
  let w : Valuation F ℤᵐ⁰ := (Valued.v : Valuation (LaurentSeries K) ℤᵐ⁰).comap Λ
  have ringEq : w.valuationSubring = v.toValuationSubring := by
    apply SetLike.ext
    intro x
    rw [Valuation.mem_valuationSubring_iff, hΛv, mem_range_ofPowerSeries_iff]
    change Valued.v (Λ x) ≤ 1 ↔ _
    rw [← LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K, neg_zero, WithZero.exp_zero]
  have val : w t₀ = WithZero.exp (-1 : ℤ) := by
    change Valued.v (Λ t₀) = _
    rw [ht₀, LaurentSeries.valuation_single_zpow]
  have nz : t₀ ≠ 0 := (Valuation.ne_zero_iff w).mp
    (val.trans_ne WithZero.exp_ne_zero)
  have order := v.ord_eq_neg_log_of_valuationSubring_eq w ringEq val nz
  rw [val, WithZero.log_exp, neg_neg] at order
  exact ⟨v.integral_iff_order.mpr (by rw [order]; exact zero_le_one), nz, order⟩

theorem chart_algebraMap_mul_zpow (Λ : F →+* LaurentSeries K) (hΛC : ∀ c : K, Λ (algebraMap K F c)
  = C c)
    {t₀ : F} (ht₀ : Λ t₀ = single 1 1) (c : K) (j : ℤ) :
    Λ (algebraMap K F c * t₀ ^ j) = single j c := by
  simp only [map_mul, map_zpow₀, hΛC, ht₀, single_one_one_zpow, HahnSeries.C_apply,
    single_mul_single, zero_add, mul_one]

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries K) (i : ℤ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  exact HahnSeries.coeff_sum i

theorem main [HasCanonicalLocalResidueKStar K F]
    (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (Λ : F →+* LaurentSeries K) (hΛC : ∀ c : K, Λ (algebraMap K F c) = C c)
    (hΛv : ∀ f : F, f ∈ v.toValuationSubring ↔ Λ f ∈ (ofPowerSeries ℤ K).range)
    {t₀ : F} (ht₀ : Λ t₀ = single 1 1) (h : F) :
    algebraMap K v.ResidueField ((Λ h).coeff (-1)) =
      v.localResidue (h * v.differentialCoeff (KaehlerDifferential.D K F t₀)) := by
  obtain ⟨integral, _, order⟩ := ord_eq_one_of_chart v Λ hΛv ht₀
  let δ := v.differentialCoeff (KaehlerDifferential.D K F t₀)
  let R := HasCanonicalLocalResidueKStar.dataKStar (K := K) (F := F) v
  let L (x : F) := algebraMap K v.ResidueField ((Λ x).coeff (-1))
  have peel (n : ℕ) (c : K) :
      L (algebraMap K F c * t₀ ^ (-((n + 1 : ℕ) : ℤ))) =
        R.res (algebraMap K F c * t₀ ^ (-((n + 1 : ℕ) : ℤ)) * δ) := by
    unfold L
    rw [chart_algebraMap_mul_zpow Λ hΛC ht₀, zpow_neg, zpow_natCast, mul_assoc,
      ← Algebra.smul_def, LinearMap.map_smul, mul_comm _ δ]
    cases n with
    | zero =>
      rw [Nat.zero_add, Nat.cast_one, coeff_single_same, pow_one]
      unfold δ
      rw [res_differentialCoeff_D_mul_inv_eq_one v hint R order]
      exact Algebra.algebraMap_eq_smul_one c
    | succ m =>
      rw [coeff_single_of_ne (by omega), map_zero]
      unfold δ
      rw [res_differentialCoeff_D_mul_pow_inv_eq_zero_of_surjective_algebraMap
        v hsurj hint R order (Nat.succ_pos m), smul_zero]
  obtain ⟨n, -, cutoff⟩ := exists_coeff_eq_zero_of_lt (Λ h)
  change L h = R.res (h * δ)
  induction n generalizing h with
  | zero =>
    rw [Nat.cast_zero, neg_zero] at cutoff
    have mem := (hΛv h).mpr ((mem_range_ofPowerSeries_iff _).mpr cutoff)
    unfold L
    rw [cutoff (-1) (by decide), map_zero, R.res_of_mem _ (mul_mem mem (hint t₀ integral))]
  | succ n ih =>
    let i := -((n + 1 : ℕ) : ℤ)
    let a := algebraMap K F ((Λ h).coeff i) * t₀ ^ i
    have expansion : Λ a = single i ((Λ h).coeff i) :=
      chart_algebraMap_mul_zpow Λ hΛC ht₀ _ i
    have nextBound (j : ℤ) (hj : j < -(n : ℤ)) : (Λ (h - a)).coeff j = 0 := by
      rw [map_sub, coeff_sub, expansion]
      rcases eq_or_ne j i with eq | ne
      · rw [eq, coeff_single_same, sub_self]
      rw [coeff_single_of_ne ne, sub_zero]
      apply cutoff
      unfold i at ne
      omega
    have reduced := ih (h - a) nextBound
    have splitL : L (h - a) = L h - L a := by
      unfold L
      rw [map_sub, coeff_sub, map_sub]
    have term : L a = R.res (a * δ) := peel n _
    rw [splitL, term, sub_mul, map_sub] at reduced
    simpa only [sub_add_cancel] using congrArg (fun x => x + R.res (a * δ)) reduced

end ResFFProof

theorem _root_.AlgebraicCurve.Place.algebraMap_coeff_neg_one_eq_localResidue_mul_differentialCoeff_D
    {K F : Type*} [Field K] [Field F] [Algebra K F] [AlgebraicCurve.HasCanonicalLocalResidueKStar
      K F]
    (v : AlgebraicCurve.Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hsurj : Function.Surjective (algebraMap K v.ResidueField))
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (Λ : F →+* LaurentSeries K) (hΛC : ∀ c : K, Λ (algebraMap K F c) = HahnSeries.C c)
    (hΛv : ∀ f : F, f ∈ v.toValuationSubring ↔ Λ f ∈ (HahnSeries.ofPowerSeries ℤ K).range)
    {t₀ : F} (ht₀ : Λ t₀ = HahnSeries.single 1 1) (h : F) :
    algebraMap K v.ResidueField ((Λ h).coeff (-1)) =
      v.localResidue (h * v.differentialCoeff (KaehlerDifferential.D K F t₀)) := by
  exact ResFFProof.main v hsurj hint Λ hΛC hΛv ht₀ h

end AlgebraicCurves.Places.Proofs.PlaceResidueCoefficient

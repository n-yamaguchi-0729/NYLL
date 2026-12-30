/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.Archimedean.Defs

public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.Units
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.OrderDual

/-! # Automorphisms of rank-one valuation subrings -/

@[expose] public section

/-- Power cofinality for small field elements tested on a surjective valuation. -/
theorem Valuation.mulArchimedean_of_small_powers {L Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hs : Function.Surjective v)
    (h : ∀ x y : L, v x < 1 → y ≠ 0 → ∃ n : ℕ, v (x ^ n) ≤ v y) : MulArchimedean Γ := by
  refine ⟨fun b {a} ha ↦ ?_⟩
  rcases le_or_gt b 1 with hb | hb
  · exact ⟨0, by simpa only [pow_zero] using hb⟩
  obtain ⟨x, rfl⟩ := hs b
  obtain ⟨y, rfl⟩ := hs a
  have hx : 0 < v x := zero_lt_one.trans hb
  have hy : 0 < v y := zero_lt_one.trans ha
  have hy' : v y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ hy).mpr ha
  obtain ⟨n, hn⟩ := h y⁻¹ x⁻¹ hy' (inv_ne_zero (v.pos_iff.mp hx))
  simp only [map_pow, map_inv₀, inv_pow] at hn
  exact ⟨n, (inv_le_inv₀ (pow_pos hy n) hx).mp hn⟩

namespace ValuationSubring

open IsLocalRing

private theorem mulArchimedean_of_maximalIdealPowers {L : Type*} [Field L]
    (A : ValuationSubring L)
    (hrk : ∀ x : L, x ≠ 0 → ∀ y : A, y ∈ maximalIdeal A →
      ∃ n : ℕ, A.valuation ((y : L) ^ n) ≤ A.valuation x) : MulArchimedean A.ValueGroup := by
  apply A.valuation.mulArchimedean_of_small_powers A.valuation_surjective
  intro y x hy hx
  let c : A := ⟨y, (A.valuation_le_one_iff y).mp hy.le⟩
  exact hrk x hx c ((A.valuation_lt_one_iff c).mpr hy)

private theorem valuation_apply_le_of_fixed_element {L : Type*} [Field L] (A : ValuationSubring L)
    [MulArchimedean A.ValueGroup]
    (π : A) (hπ : π ∈ maximalIdeal A) (hπ0 : (π : L) ≠ 0)
    (σ : L ≃+* L) (hA : ∀ a : L, a ∈ A ↔ σ a ∈ A) (hσπ : σ (π : L) = (π : L))
    (a : L) (ha : a ≠ 0) : A.valuation (σ a) ≤ A.valuation a := by
  by_contra! h
  let v := A.valuation
  have hσa : σ a ≠ 0 := fun hz => ha (σ.injective (hz.trans σ.map_zero.symm))
  have hratio : v (a / σ a) < 1 := by
    rw [map_div₀, div_lt_one₀ (v.pos_iff.mpr hσa)]
    exact h
  have hratioPos : 0 < v (a / σ a) := v.pos_iff.mpr (div_ne_zero ha hσa)
  have hπPos : 0 < v (π : L) := v.pos_iff.mpr hπ0
  have hbase : 1 < (v (a / σ a))⁻¹ := (one_lt_inv₀ hratioPos).mpr hratio
  obtain ⟨n, hn⟩ := MulArchimedean.arch (v (π : L))⁻¹ hbase
  rw [inv_pow] at hn
  have hpow : v (a / σ a) ^ n ≤ v (π : L) :=
    (inv_le_inv₀ hπPos (pow_pos hratioPos n)).mp hn
  let b : L := a ^ n
  have hσb : σ b = (σ a) ^ n := map_pow σ a n
  have hσb0 : σ b ≠ 0 := by
    rw [hσb]
    exact pow_ne_zero n hσa
  have hgap : v b ≤ v (π : L) * v (σ b) := by
    have hv : v (a / σ a) ^ n = v b / v (σ b) := by
      rw [hσb]
      change v (a / σ a) ^ n = v (a ^ n) / v ((σ a) ^ n)
      simp only [map_div₀, div_pow, map_pow]
    rw [hv, div_le_iff₀ (v.pos_iff.mpr hσb0)] at hpow
    exact hpow
  let u : A.ValueGroupˣ := Units.mk0 (v (π : L)) hπPos.ne'
  let w : A.ValueGroupˣ := Units.mk0 (v b) (v.ne_zero_iff.mpr (pow_ne_zero n ha))
  have hu : (1 : (A.ValueGroupˣ)ᵒᵈ) < OrderDual.toDual u := (A.valuation_lt_one_iff π).mp hπ
  obtain ⟨m, hm, -⟩ := existsUnique_zpow_near_of_one_lt hu (OrderDual.toDual w)
  have hupper : v b ≤ v (π : L) ^ m := by
    have hc : w.val ≤ (u ^ m).val := hm.1
    simpa only [Units.val_zpow_eq_zpow_val, u, w, Units.val_mk0] using hc
  have hlower : v (π : L) ^ (m + 1) < v b := by
    have hc : (u ^ (m + 1)).val < w.val := hm.2
    simpa only [Units.val_zpow_eq_zpow_val, u, w, Units.val_mk0] using hc
  obtain ⟨c, hc⟩ := (A.valuation_le_iff b ((π : L) ^ m)).mp (by rwa [map_zpow₀])
  have hσc : σ (c : L) * (π : L) ^ m = σ b := by
    simpa only [map_mul, map_zpow₀, hσπ] using congrArg σ hc
  have hσupper := (A.valuation_le_iff (σ b) ((π : L) ^ m)).mpr
    ⟨⟨σ (c : L), (hA c).mp c.property⟩, hσc⟩
  rw [map_zpow₀] at hσupper
  have hbound : v b ≤ v (π : L) ^ (m + 1) := hgap.trans (by
    rw [zpow_add_one₀ hπPos.ne' m, mul_comm (v (π : L) ^ m)]
    exact mul_le_mul_of_nonneg_left hσupper hπPos.le)
  exact (not_lt_of_ge hbound) hlower

/-- An automorphism preserving a rank-one valuation ring and fixing a nonzero element of its
maximal ideal acts on each nonzero field element by multiplication by a unit of the valuation
  ring. -/
theorem exists_unit_apply_eq_mul_of_mem_iff_apply_mem_of_rankOne
    {L : Type*} [Field L] (A : ValuationSubring L)
    (π : A) (hπ : π ∈ IsLocalRing.maximalIdeal A) (hπ0 : π ≠ 0)
    (hrk : ∀ x : L, x ≠ 0 → ∀ y : A, y ∈ IsLocalRing.maximalIdeal A →
      ∃ n : ℕ, A.valuation ((y : L) ^ n) ≤ A.valuation x)
    (σ : L ≃+* L) (hA : ∀ a : L, a ∈ A ↔ σ a ∈ A) (hσπ : σ (π : L) = (π : L)) :
    ∀ a : L, a ≠ 0 → ∃ u : Aˣ, σ a = u * a := by
  intro a ha
  let : MulArchimedean A.ValueGroup := mulArchimedean_of_maximalIdealPowers A hrk
  have hπL : (π : L) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have hσa : σ a ≠ 0 := fun h => ha (σ.injective (h.trans σ.map_zero.symm))
  have hsymm (x : L) : x ∈ A ↔ σ.symm x ∈ A := by
    simpa only [σ.apply_symm_apply] using (hA (σ.symm x)).symm
  have hfix : σ.symm (π : L) = (π : L) := by
    simpa only [σ.symm_apply_apply] using (congrArg σ.symm hσπ).symm
  have hle := valuation_apply_le_of_fixed_element A π hπ hπL σ hA hσπ a ha
  have hge := valuation_apply_le_of_fixed_element A π hπ hπL σ.symm hsymm hfix (σ a) hσa
  rw [σ.symm_apply_apply] at hge
  obtain ⟨u, hu⟩ := (A.valuation_eq_iff (σ a) a).mp (hle.antisymm hge)
  exact ⟨u, hu.symm⟩

end ValuationSubring

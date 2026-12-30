/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import StacksFrontier.RingTheory.Valuation.Criteria

/-! # Powers with a prescribed nonunit over a Noetherian valuation ring -/

@[expose] public section

namespace ValuationSubring

open IsLocalRing

universe u

/-- A nonzero element has a positive power that differs from an integer power of the
prescribed nonzero nonunit by a valuation-ring unit. -/
theorem exists_pow_eq_unit_mul_zpow_of_isAlgebraic_of_isNoetherianRing
    {L : Type u} [Field L] (A : ValuationSubring L)
    (A₀ : Type u) [CommRing A₀] [IsNoetherianRing A₀]
    (ι : A₀ →+* A) (_hι : Function.Injective ι)
    (K₀ : Subfield L)
    (hrange : Set.range (fun a : A₀ => ((ι a : A) : L)) = (A : Set L) ∩ (K₀ : Set L))
    [Algebra.IsAlgebraic K₀ L]
    (π : A) (hπ : π ∈ IsLocalRing.maximalIdeal A) (hπ0 : π ≠ 0) :
    ∀ x : L, x ≠ 0 → ∃ (N : ℕ) (a : ℤ) (u : Aˣ), 0 < N ∧ x ^ N = ((u : A) : L) * (π : L) ^ a := by
  intro x hx
  let B := A.comap (algebraMap K₀ L)
  let f : A₀ →+* L := A.subtype.comp ι
  have hfK (a : A₀) : f a ∈ K₀ := by
    have ha : f a ∈ Set.range (fun a : A₀ => ((ι a : A) : L)) := ⟨a, rfl⟩
    rw [hrange] at ha
    exact ha.2
  let fK : A₀ →+* K₀ := f.codRestrict K₀ hfK
  let fB : A₀ →+* B := fK.codRestrict B fun a => (ι a).property
  have hsurj : Function.Surjective fB := by
    intro b
    have hb : ((b : K₀) : L) ∈ (A : Set L) ∩ (K₀ : Set L) := ⟨b.property, (b : K₀).property⟩
    rw [← hrange] at hb
    obtain ⟨a, ha⟩ := hb
    exact ⟨a, Subtype.ext (Subtype.ext ha)⟩
  have hB : IsNoetherianRing B := isNoetherianRing_of_surjective A₀ B fB hsurj
  have hπL : (π : L) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have hπv : A.valuation (π : L) < 1 := (A.valuation_lt_one_iff π).mp hπ
  obtain ⟨n₁, hn₁, c₁, hc₁, h₁⟩ :=
    A.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic (E := K₀) hπL
  obtain ⟨n₂, hn₂, c₂, hc₂, h₂⟩ :=
    A.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic (E := K₀) hx
  have hc₁v : A.valuation (algebraMap K₀ L c₁) < 1 := by
    rw [← h₁, map_pow]
    exact pow_lt_one hπv hn₁.ne'
  let b₁ : B := ⟨c₁, (A.valuation_le_one_iff _).mp hc₁v.le⟩
  have hb₁0 : b₁ ≠ 0 := fun h => hc₁ (congrArg Subtype.val h)
  let j := A.comapHom (algebraMap K₀ L)
  have hb₁m : b₁ ∈ maximalIdeal B := by
    apply (IsLocalRing.mem_maximalIdeal b₁).mpr
    intro hu
    exact hc₁v.ne ((A.valuation_eq_one_iff (j b₁)).mp (hu.map j))
  have hnfield : ¬ IsField B := by
    intro h
    rw [isField_iff_maximalIdeal_eq.mp h, Ideal.mem_bot] at hb₁m
    exact hb₁0 hb₁m
  have : IsDiscreteValuationRing B :=
    ((valuation_ring_noetherian_iff_dvr_or_field B).mp hB).resolve_right hnfield
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  let v₀ := A.valuation.comap (algebraMap K₀ L)
  let vB := v₀.comap (algebraMap B K₀)
  have hunit (u : Bˣ) : vB (u : B) = 1 :=
    A.valuation_unit (Units.map j.toMonoidHom u)
  obtain ⟨m, u₁, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb₁0 hϖ
  have hc₁pow : A.valuation (algebraMap K₀ L c₁) = vB ϖ ^ m := by
    change vB b₁ = _
    rw [hm, map_mul, map_pow, hunit, one_mul]
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => hc₁v.ne (by
    simpa only [h, pow_zero] using hc₁pow)
  obtain ⟨k, u₂, hk⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hc₂
  have hc₂pow : v₀ c₂ = vB ϖ ^ k := by
    rw [hk, Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀]
    change vB (u₂ : B) * vB ϖ ^ k = _
    rw [hunit, one_mul]
  have hπpow : A.valuation (π : L) ^ n₁ = vB ϖ ^ m :=
    (map_pow A.valuation (π : L) n₁).symm.trans (h₁.trans hc₁pow)
  have hxpow : A.valuation x ^ n₂ = vB ϖ ^ k :=
    (map_pow A.valuation x n₂).symm.trans (h₂.trans hc₂pow)
  have hvalue : A.valuation (x ^ (n₂ * m)) = A.valuation ((π : L) ^ ((n₁ : ℤ) * k)) := by
    calc
      _ = (A.valuation x ^ n₂) ^ m := by rw [map_pow, pow_mul]
      _ = (vB ϖ ^ k) ^ m := by rw [hxpow]
      _ = (vB ϖ ^ m) ^ k := by
        rw [← zpow_natCast (vB ϖ ^ k), ← zpow_mul, mul_comm k (m : ℤ),
          zpow_mul, zpow_natCast]
      _ = (A.valuation (π : L) ^ n₁) ^ k := by rw [hπpow]
      _ = _ := by rw [map_zpow₀, zpow_mul, zpow_natCast]
  obtain ⟨u, hu⟩ := (A.valuation_eq_iff _ _).mp hvalue
  exact ⟨n₂ * m, (n₁ : ℤ) * k, u, Nat.mul_pos hn₂ hmpos, hu.symm⟩

end ValuationSubring

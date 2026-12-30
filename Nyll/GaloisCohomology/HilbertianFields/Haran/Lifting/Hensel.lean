/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Lifting a separable splitting to a power series ring

Lifting each simple root gives all roots of a monic polynomial when
its reduction splits into distinct linear factors.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

variable {L : Type*} [Field L] {p : (PowerSeries L)[X]}

/-- Each root of the separable reduction of a polynomial over a power series
ring lifts to a root in the power series ring. -/
theorem exists_root_of_separable_constantCoeff
    (hs : (p.map PowerSeries.constantCoeff).Separable)
    {a : L} (ha : (p.map PowerSeries.constantCoeff).IsRoot a) :
    ∃ b : PowerSeries L, p.IsRoot b ∧ PowerSeries.constantCoeff b = a := by
  have he (q : (PowerSeries L)[X]) :
      PowerSeries.constantCoeff (q.eval (PowerSeries.C a)) =
        (q.map PowerSeries.constantCoeff).eval a := by
    rw [← eval₂_at_apply, PowerSeries.constantCoeff_C, eval_map]
  have hd : (p.map PowerSeries.constantCoeff).derivative.eval a ≠ 0 := by
    rw [← eval₂_id]
    exact hs.eval₂_derivative_ne_zero (RingHom.id L) (by rw [eval₂_id]; exact ha)
  have hz : p.eval (PowerSeries.C a) ∈ Ideal.span {(PowerSeries.X : PowerSeries L)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, he]
    exact ha
  have hu : IsUnit (p.derivative.eval (PowerSeries.C a)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, he, ← derivative_map]
    exact hd
  obtain ⟨b, hb, hb'⟩ := HenselianRing.exists_isRoot hz (hu.map _)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hb'
  exact ⟨b, hb, hb'⟩

/-- A monic polynomial over a power series ring splits if the reduction
at the origin is separable and splits. -/
theorem splits_of_separable_constantCoeff (hm : p.Monic)
    (hs : (p.map PowerSeries.constantCoeff).Separable)
    (hsp : (p.map PowerSeries.constantCoeff).Splits) : p.Splits := by
  have hincl : (p.map PowerSeries.constantCoeff).roots ⊆ p.roots.map PowerSeries.constantCoeff := by
    intro a ha
    obtain ⟨b, hb, hb'⟩ := exists_root_of_separable_constantCoeff hs
      ((mem_roots (hm.map _).ne_zero).mp ha)
    exact Multiset.mem_map.mpr ⟨b, (mem_roots hm.ne_zero).mpr hb, hb'⟩
  have hle := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots hs)).mpr hincl)
  rw [Multiset.card_map, ← hsp.natDegree_eq_card_roots, hm.natDegree_map] at hle
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' _) hle)

end HilbertianFields.Haran

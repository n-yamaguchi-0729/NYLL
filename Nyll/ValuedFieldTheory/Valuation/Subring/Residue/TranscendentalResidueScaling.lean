/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Scaling by constants at a transcendental residue

Over algebraically closed constants every polynomial splits. Testing the
linear factors alone computes all values on the rational function field.
Algebraic extensions add only roots of these values, which are already
realized by constants.
-/

@[expose] public section

namespace ValuationSubring

open Polynomial

private theorem constant_value_on_simple_extension
    {L F Γ : Type*} [Field L] [IsAlgClosed L] [Field F] [Algebra L F]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) (f : F)
    (hlinear : ∀ a : L, ∃ c : L, w (f - algebraMap L F a) = w (algebraMap L F c))
    (x : IntermediateField.adjoin L ({f} : Set F)) :
    ∃ c : L, w (x : F) = w (algebraMap L F c) := by
  have hprod (s : Multiset L) : ∃ c : L,
      w (aeval f (s.map fun a ↦ X - C a).prod) = w (algebraMap L F c) := by
    induction s using Multiset.induction_on with
    | empty =>
      exact ⟨1, by simp only [Multiset.map_zero, Multiset.prod_zero, map_one]⟩
    | cons a s ih =>
      obtain ⟨c, hc⟩ := hlinear a
      obtain ⟨d, hd⟩ := ih
      refine ⟨c * d, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
        map_mul, hc, hd, map_mul, map_mul]
  have hpoly (p : L[X]) : ∃ c : L, w (aeval f p) = w (algebraMap L F c) := by
    obtain ⟨d, hd⟩ := hprod p.roots
    refine ⟨p.leadingCoeff * d, ?_⟩
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [map_mul, aeval_C, map_mul, hd, map_mul, map_mul]
  have hx := x.property
  rw [IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨p, q, hpq⟩ := hx
  obtain ⟨a, ha⟩ := hpoly p
  obtain ⟨b, hb⟩ := hpoly q
  refine ⟨a / b, ?_⟩
  rw [hpq, map_div₀, ha, hb, map_div₀, map_div₀]

theorem exists_smul_mem_of_transcendental_residue
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    (O : ValuationSubring F) (hO : ∀ x : L, algebraMap L F x ∈ O ↔ x ∈ A)
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (ρ : O →+* Fbar) (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ a : A, ρ ⟨algebraMap L F a, (hO a).mpr a.property⟩ =
      algebraMap (IsLocalRing.ResidueField A) Fbar (IsLocalRing.residue A a))
    (f : F) (hf : f ∈ O)
    (htr : Transcendental (IsLocalRing.ResidueField A) (ρ ⟨f, hf⟩))
    [Algebra.IsAlgebraic (IntermediateField.adjoin L ({f} : Set F)) F]
    (h : F) (hh : h ≠ 0) :
    ∃ c : L, ∃ hc : c • h ∈ O, ρ ⟨c • h, hc⟩ ≠ 0 := by
  let w := O.valuation
  have unit_test (z : O) : ρ z ≠ 0 ↔ w (z : F) = 1 := by
    rw [ne_eq, ← RingHom.mem_ker, hker, IsLocalRing.notMem_maximalIdeal]
    exact O.valuation_eq_one_iff z
  have linear (a : L) : ∃ c : L, w (f - algebraMap L F a) = w (algebraMap L F c) := by
    by_cases ha : a ∈ A
    · let u : O := ⟨algebraMap L F a, (hO a).mpr ha⟩
      let z : O := ⟨f, hf⟩
      have hn : ρ (z - u) ≠ 0 := by
        rw [map_sub, sub_ne_zero]
        intro he
        have ht : Transcendental (IsLocalRing.ResidueField A) (ρ z) := htr
        apply ht
        rw [he, show ρ u = _ from hρ ⟨a, ha⟩]
        exact isAlgebraic_algebraMap _
      refine ⟨1, ?_⟩
      rw [map_one, map_one]
      exact (unit_test _).mp hn
    · have hl : 1 < w (algebraMap L F a) :=
        lt_of_not_ge fun hle ↦ ha ((hO a).mp ((O.valuation_le_one_iff _).mp hle))
      exact ⟨a, w.map_sub_eq_of_lt_right (((O.valuation_le_one_iff f).mpr hf).trans_lt hl)⟩
  obtain ⟨n, hn, x, _, hx⟩ :=
    O.exists_pow_valuation_eq_valuation_algebraMap_of_isAlgebraic
      (E := IntermediateField.adjoin L ({f} : Set F)) hh
  obtain ⟨a, ha⟩ := constant_value_on_simple_extension w f linear x
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hpow : w h ^ n = w (algebraMap L F b) ^ n := by
    rw [← map_pow, ← map_pow, ← map_pow, hb]
    exact hx.trans ha
  have hbval : w (algebraMap L F b) = w h :=
    ((pow_left_inj₀ zero_le zero_le hn.ne').mp hpow).symm
  have hu : w (b⁻¹ • h) = 1 := by
    rw [Algebra.smul_def, map_inv₀, map_mul, map_inv₀, hbval,
      inv_mul_cancel₀ (w.ne_zero_iff.mpr hh)]
  have hm := (O.valuation_le_one_iff _).mp hu.le
  exact ⟨b⁻¹, hm, (unit_test ⟨_, hm⟩).mpr hu⟩

end ValuationSubring

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! # Reflection of the nonzero graded depths around the midpoint -/

public section

namespace JannsenWingberg.Arithmetic

/-- There are `(p - 1) * k` nonzero graded depths below `p * k`. -/
theorem card_principalUnit_nonmultiple_depths (p k : ℕ) (hp : 0 < p) :
    ((Finset.Ico 1 (p * k)).filter (fun i => ¬ p ∣ i)).card = (p - 1) * k := by
  let I := (Finset.Ico 1 (p * k)).filter (fun i => ¬ p ∣ i)
  have hDecomp (i : I) : (i : ℕ) = p * (i.val / p) + (i.val % p - 1 + 1) := by
    have hnot := (Finset.mem_filter.mp i.property).2
    rw [Nat.dvd_iff_mod_eq_zero] at hnot
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hnot)]
    exact (Nat.div_add_mod _ _).symm
  let f (i : I) : Fin k × Fin (p - 1) :=
    ⟨⟨i.val / p, (Nat.div_lt_iff_lt_mul hp).mpr
        (Nat.mul_comm p k ▸ (Finset.mem_Ico.mp (Finset.mem_filter.mp i.property).1).2)⟩,
      ⟨i.val % p - 1, by
        have hm := Nat.mod_lt i.val hp
        have hnot := (Finset.mem_filter.mp i.property).2
        rw [Nat.dvd_iff_mod_eq_zero] at hnot
        omega⟩⟩
  let g (i : Fin k × Fin (p - 1)) : I := by
    have hR : i.2.val + 1 < p := by have := i.2.isLt; omega
    have hB : p * i.1.val + (i.2.val + 1) < p * k := calc
      _ < p * i.1.val + p := Nat.add_lt_add_left hR _
      _ = p * (i.1.val + 1) := (Nat.mul_succ _ _).symm
      _ ≤ p * k := Nat.mul_le_mul_left p i.1.isLt
    refine ⟨p * i.1.val + (i.2.val + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, hB⟩, ?_⟩⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
    exact Nat.succ_ne_zero _
  let e : I ≃ Fin k × Fin (p - 1) :=
    ⟨f, g, fun i => Subtype.ext (hDecomp i).symm, fun i => by
      have hr : i.2.val + 1 < p := by have := i.2.isLt; omega
      apply Prod.ext <;> apply Fin.ext
      · change (p * i.1.val + (i.2.val + 1)) / p = i.1.val
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
      · change (p * i.1.val + (i.2.val + 1)) % p - 1 = i.2.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.add_sub_cancel]⟩
  have hCard := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hCard
  exact hCard

/-- The reflection `i ↦ p*k-i` exchanges the nonmultiples of `p` below and
above the midpoint. There is no retained midpoint when `p` is odd. -/
theorem twice_card_principalUnit_midpoint (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    let c := p * k
    let I := (Finset.Ico 1 c).filter (fun i => ¬ p ∣ i)
    2 * (I.filter (fun i => c < 2 * i)).card = I.card := by
  intro c I
  let high := I.filter (fun i => c < 2 * i)
  let low := I.filter (fun i => 2 * i < c)
  have hnDvd (i : ℕ) (hi : i ≤ c) (h : ¬ p ∣ i) : ¬ p ∣ c - i := by
    intro hh
    have h' := Nat.dvd_sub (show p ∣ c from dvd_mul_right p k) hh
    rw [Nat.sub_sub_self hi] at h'
    exact h h'
  have hMap (i : ℕ) (hi : i ∈ I) : c - i ∈ I := by
    change i ∈ (Finset.Ico 1 c).filter (fun j => ¬p ∣ j) at hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    change c - i ∈ (Finset.Ico 1 c).filter (fun j => ¬p ∣ j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hnDvd i hi.1.2.le hi.2⟩
  have hI_lt (i : ℕ) (hi : i ∈ I) : i < c :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
  have hcard : high.card = low.card := by
    apply Finset.card_bij' (fun i _ => c - i) (fun i _ => c - i)
    · intro i hi
      obtain ⟨hiI, h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hMap i hiI, by have := hI_lt i hiI; omega⟩
    · intro i hi
      obtain ⟨hiI, h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hMap i hiI, by have := hI_lt i hiI; omega⟩
    · intro i hi
      exact Nat.sub_sub_self (hI_lt i (Finset.mem_filter.mp hi).1).le
    · intro i hi
      exact Nat.sub_sub_self (hI_lt i (Finset.mem_filter.mp hi).1).le
  have hpart : I.filter (fun i => ¬ c < 2 * i) = low := by
    ext i
    simp only [low, Finset.mem_filter]
    refine and_congr_right fun hi => ⟨fun h => ?_, fun h => Nat.not_lt.mpr h.le⟩
    have hnMid : 2 * i ≠ c := by
      intro he
      have hd : p ∣ 2 * i := he.symm ▸ (show p ∣ c from dvd_mul_right p k)
      have htwo : ¬ p ∣ 2 := fun hd' =>
        hp2 (((Nat.dvd_prime Nat.prime_two).mp hd').resolve_left hp.ne_one)
      exact (Finset.mem_filter.mp hi).2 ((hp.dvd_mul.mp hd).resolve_left htwo)
    omega
  have hpairs := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => c < 2 * i)
  rw [hpart] at hpairs
  change high.card + low.card = I.card at hpairs
  rw [← hcard] at hpairs
  change 2 * high.card = I.card
  exact (two_mul _).trans hpairs

end JannsenWingberg.Arithmetic

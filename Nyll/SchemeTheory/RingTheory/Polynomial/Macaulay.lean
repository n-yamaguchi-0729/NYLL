/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Macaulay raising

Track the current binomial interval as the argument increases. Pascal's
identity expresses the raised number as the original number plus a sum of
binomials one degree higher. The inverse threshold of raising one degree
below describes exactly how much of the raised value remains after
subtracting the input.
-/

@[expose] public section

namespace Nat
namespace Macaulay

/-- Index of the interval between consecutive binomial coefficients of order d+1. -/
def top (d : ℕ) : ℕ → ℕ
  | 0 => d
  | a + 1 =>
    let k := top d a
    if (k + 1).choose (d + 1) ≤ a + 1 then k + 1 else k

private theorem interval (d a : ℕ) :
    (top d a).choose (d + 1) ≤ a ∧ a < (top d a + 1).choose (d + 1) ∧ d ≤ top d a := by
  induction a with
  | zero =>
    rw [top, Nat.choose_succ_self, Nat.choose_self]
    exact ⟨le_rfl, Nat.zero_lt_one, le_rfl⟩
  | succ a ih =>
    simp only [top]
    split
    · rename_i hit
      have step := Nat.choose_pos (show d ≤ top d a + 1 by omega)
      have := Nat.choose_succ_succ' (top d a + 1) d
      omega
    · omega

theorem d_le_top (d a : ℕ) : d ≤ top d a := (interval d a).2.2

private theorem cuts (d a k : ℕ) : k ≤ top d a ↔ k.choose (d + 1) ≤ a := by
  constructor
  · intro le
    exact (Nat.choose_le_choose _ le).trans (interval d a).1
  · intro fits
    apply le_of_not_gt
    intro lt
    exact (interval d a).2.1.not_ge ((Nat.choose_le_choose _ lt).trans fits)

theorem top_lt_of_lt_choose (d a k : ℕ) (h : a < k.choose (d + 1)) : top d a < k :=
  lt_of_not_ge (fun le => h.not_ge ((cuts d a k).mp le))

theorem top_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : top d a ≤ top d b :=
  (cuts d b _).mpr ((interval d a).1.trans h)

theorem top_zero_right (d : ℕ) : top d 0 = d := rfl

theorem top_zero_left (a : ℕ) : top 0 a = a := by
  have h := interval 0 a
  simp only [Nat.zero_add, Nat.choose_one_right] at h
  omega

/-- Offset of a within its binomial interval. -/
def rem (d a : ℕ) := a - (top d a).choose (d + 1)

theorem rem_add_choose (d a : ℕ) : rem d a + (top d a).choose (d + 1) = a :=
  Nat.sub_add_cancel (interval d a).1

theorem rem_zero_left (a : ℕ) : rem 0 a = 0 := by
  simp only [rem, top_zero_left, Nat.zero_add, Nat.choose_one_right, Nat.sub_self]

theorem rem_lt (d a : ℕ) : rem d a < (top d a).choose d := by
  have lt := (interval d a).2.1
  rw [Nat.choose_succ_succ'] at lt
  have := rem_add_choose d a
  omega

private theorem locate (d k r : ℕ) (hr : r < k.choose d) :
    top d (k.choose (d + 1) + r) = k ∧ rem d (k.choose (d + 1) + r) = r := by
  have eq : top d (k.choose (d + 1) + r) = k := by
    refine le_antisymm (Nat.le_of_lt_succ (top_lt_of_lt_choose _ _ _ ?_))
      ((cuts _ _ _).mpr (Nat.le_add_right _ _))
    rw [Nat.choose_succ_succ' k d]
    omega
  exact ⟨eq, by rw [rem, eq, Nat.add_sub_cancel_left]⟩

/-- The contribution beyond the input itself. -/
def excess : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, a => (top d a).choose (d + 2) + excess d (rem d a)

end Macaulay

open Macaulay

/-- Raise the degree of every binomial in the Macaulay representation. -/
def macaulayPow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, a => a + excess (d + 1) a

namespace Macaulay

theorem macaulayPow_zero (a : ℕ) : macaulayPow 0 a = 0 := rfl

theorem le_macaulayPow (d a : ℕ) : a ≤ macaulayPow (d + 1) a := Nat.le_add_right _ _

theorem macaulayPow_succ (d a : ℕ) :
    macaulayPow (d + 1) a = (top d a + 1).choose (d + 2) + macaulayPow d (rem d a) := by
  have rest : macaulayPow d (rem d a) = rem d a + excess d (rem d a) := by
    cases d with
    | zero => simp only [rem_zero_left, macaulayPow, excess, Nat.add_zero]
    | succ => rfl
  rw [rest, macaulayPow, excess, Nat.choose_succ_succ' _ (d + 1)]
  have := rem_add_choose d a
  rw [Nat.add_assoc d 1 1]
  omega

theorem macaulayPow_zero_right (d : ℕ) : macaulayPow d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [macaulayPow_succ, top_zero_right, Nat.choose_succ_self,
      show rem d 0 = 0 from Nat.zero_sub _, ih]

theorem macaulayPow_one (a : ℕ) : macaulayPow 1 a = (a + 1).choose 2 := by
  rw [macaulayPow_succ, top_zero_left, macaulayPow_zero, Nat.add_zero]

private theorem block (d k r : ℕ) (hr : r < k.choose d) :
    macaulayPow (d + 1) (k.choose (d + 1) + r) =
      (k + 1).choose (d + 2) + macaulayPow d r := by
  obtain ⟨index, offset⟩ := locate d k r hr
  rw [macaulayPow_succ, index, offset]

theorem macaulayPow_succ_choose (d K : ℕ) (hK : d ≤ K) :
    macaulayPow (d + 1) (K.choose (d + 1)) = (K + 1).choose (d + 2) := by
  simpa only [macaulayPow_zero_right, Nat.add_zero] using block d K 0 (Nat.choose_pos hK)

/-- Raising advances the interval by one. Its offset is raised recursively. -/
private theorem advance (d a : ℕ) :
    top (d + 1) (macaulayPow (d + 1) a) = top d a + 1 ∧
    rem (d + 1) (macaulayPow (d + 1) a) = macaulayPow d (rem d a) := by
  induction d generalizing a with
  | zero =>
    rw [macaulayPow_succ, macaulayPow_zero]
    exact locate 1 (top 0 a + 1) 0 (Nat.choose_pos (Nat.succ_pos _))
  | succ d ih =>
    have less := top_lt_of_lt_choose d _ _ (rem_lt (d + 1) a)
    have bound : macaulayPow (d + 1) (rem (d + 1) a) < (top (d + 1) a + 1).choose (d + 2) := by
      apply lt_of_not_ge
      intro h
      have bad := (cuts (d + 1) _ _).mpr h
      rw [(ih _).1] at bad
      omega
    rw [macaulayPow_succ (d + 1) a]
    exact locate _ _ _ bound

theorem top_macaulayPow (d a : ℕ) :
    top (d + 1) (macaulayPow (d + 1) a) = top d a + 1 := (advance d a).1

theorem rem_macaulayPow (d a : ℕ) :
    rem (d + 1) (macaulayPow (d + 1) a) = macaulayPow d (rem d a) := (advance d a).2

theorem macaulayPow_strictMono (d : ℕ) : StrictMono (macaulayPow (d + 1)) := by
  induction d with
  | zero =>
    intro a b lt
    apply lt_of_not_ge
    intro le
    have h := top_mono 1 le
    rw [top_macaulayPow, top_macaulayPow, top_zero_left, top_zero_left] at h
    omega
  | succ d ih =>
    intro a b lt
    rcases (top_mono (d + 1) lt.le).eq_or_lt with same | different
    · have left := rem_add_choose (d + 1) a
      have right := rem_add_choose (d + 1) b
      rw [same] at left
      rw [macaulayPow_succ (d + 1) a, macaulayPow_succ (d + 1) b, same]
      have := ih (show rem (d + 1) a < rem (d + 1) b by omega)
      omega
    · apply lt_of_not_ge
      intro le
      have h := top_mono (d + 2) le
      rw [top_macaulayPow, top_macaulayPow] at h
      omega

theorem macaulayPow_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : macaulayPow d a ≤ macaulayPow d b := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact (macaulayPow_strictMono d).monotone h

theorem lt_of_macaulayPow_add_le {d t s : ℕ}
    (h : macaulayPow d t + s ≤ macaulayPow d s) (hs : 0 < s) : t < s :=
  lt_of_not_ge fun le => by have := macaulayPow_mono d le; omega

/-- Split a into a threshold s and a complementary index t.
The threshold is the first input whose raise in the previous degree
covers a. In degree zero, only the test at input zero is needed. -/
private theorem threshold (d a : ℕ) :
    ∃ s t : ℕ, a = s + t ∧
      macaulayPow (d + 1) t + a = macaulayPow (d + 1) a ∧
      (∀ i, s ≤ i ↔ a ≤ macaulayPow d i ∨ (d = 0 ∧ 0 < i)) ∧
      ∀ k, d < k → a < (k + 1).choose (d + 1) → t < k.choose (d + 1) := by
  induction d generalizing a with
  | zero =>
    cases a with
    | zero =>
      refine ⟨0, 0, rfl, rfl, fun i => ?_, fun k hk _ => Nat.choose_pos hk⟩
      exact iff_of_true (Nat.zero_le _) (.inl (Nat.zero_le _))
    | succ a =>
      refine ⟨1, a, by omega, ?_, ?_, ?_⟩
      · rw [macaulayPow_one, macaulayPow_one, Nat.choose_succ_succ' (a + 1) 1,
          Nat.choose_one_right]
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega
      · intro i
        rw [macaulayPow_zero]
        omega
      · intro k _ h
        rw [Nat.choose_one_right] at h ⊢
        omega
  | succ d ih =>
    by_cases ha : a = 0
    · subst a
      exact ⟨0, 0, rfl, rfl, fun _ => iff_of_true (Nat.zero_le _) (.inl (Nat.zero_le _)),
        fun _ hk _ => Nat.choose_pos hk⟩
    have big : d + 1 < top (d + 1) a := by
      apply (cuts (d + 1) a (d + 2)).mpr
      rw [Nat.choose_self]
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show top (d + 1) a ≠ 0 by omega)
    change top (d + 1) a = k + 1 at hk
    let r := rem (d + 1) a
    have kr : d + 1 ≤ k := by omega
    have hr : r < (k + 1).choose (d + 1) := by
      rw [← hk]
      exact rem_lt (d + 1) a
    have parts : a = (k + 1).choose (d + 2) + r := by
      rw [← hk, add_comm]
      exact (rem_add_choose _ _).symm
    obtain ⟨s, t, st, delta, first, size⟩ := ih r
    have tail := size k kr hr
    have small : s ≤ k.choose d := by
      rw [first]
      cases d with
      | zero => exact .inr ⟨rfl, Nat.choose_pos (Nat.zero_le _)⟩
      | succ d =>
        exact .inl (hr.le.trans_eq (macaulayPow_succ_choose d k (by omega)).symm)
    have bound := (interval (d + 1) a).2.1
    rw [hk] at bound
    have pascal := Nat.choose_succ_succ' k (d + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    refine ⟨k.choose (d + 1) + s, k.choose (d + 2) + t, by omega, ?_, ?_, ?_⟩
    · have value : macaulayPow (d + 2) a =
          (k + 2).choose (d + 3) + macaulayPow (d + 1) r := by
        rw [parts]
        exact block (d + 1) _ _ hr
      rw [value, block (d + 1) _ _ tail]
      have next := Nat.choose_succ_succ' (k + 1) (d + 2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    · intro i
      have left := macaulayPow_succ_choose d k (by omega)
      have right := macaulayPow_succ_choose d (k + 1) (by omega)
      rcases lt_or_ge i (k.choose (d + 1)) with below | above
      · have := (macaulayPow_strictMono d) below
        omega
      by_cases after : (k + 1).choose (d + 1) ≤ i
      · have := macaulayPow_mono (d + 1) after
        have step := Nat.choose_succ_succ' k d
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le above
      have cutoff : j < k.choose d := by
        rw [Nat.choose_succ_succ' k d] at after
        omega
      rw [block d _ _ cutoff]
      have test := first j
      have bottom : d = 0 → j = 0 := by
        intro h
        rw [h, Nat.choose_zero_right] at cutoff
        omega
      omega
    · intro m _ hm
      have upper := top_lt_of_lt_choose (d + 1) _ _ hm
      have := Nat.choose_le_choose (d + 2) (show k + 1 ≤ m by omega)
      omega

/-- A bound in degree d is equivalent to a gap in degree d+1. -/
theorem gap_iff {d a b : ℕ} (hd : 0 < d) :
    macaulayPow (d + 1) b + a ≤ macaulayPow (d + 1) a ↔
      b ≤ a ∧ a ≤ macaulayPow d (a - b) := by
  obtain ⟨s, t, sum, gap, first, _⟩ := threshold d a
  have order : macaulayPow (d + 1) b ≤ macaulayPow (d + 1) t ↔ b ≤ t :=
    (macaulayPow_strictMono d).le_iff_le
  have test := first (a - b)
  omega

theorem macaulayPow_macaulayPow (d a : ℕ) :
    macaulayPow (d + 1) (macaulayPow d a) =
      macaulayPow d a + macaulayPow (d + 1) (macaulayPow d a - a) := by
  cases d with
  | zero => rw [macaulayPow_zero, Nat.zero_sub, Nat.zero_add, macaulayPow_zero_right]
  | succ d =>
    obtain ⟨s, t, sum, gap, first, _⟩ := threshold (d + 1) (macaulayPow (d + 1) a)
    have lower := first s
    have upper := first a
    have lt : macaulayPow (d + 1) a ≤ macaulayPow (d + 1) s ↔ a ≤ s :=
      (macaulayPow_strictMono d).le_iff_le
    have eq : macaulayPow (d + 1) a - a = t := by omega
    rw [eq, ← gap, add_comm]

end Macaulay

theorem macaulayPow_lt_macaulayPow_of_lt {d : ℕ} (hd : 1 ≤ d) {a b : ℕ} (h : a < b) :
    macaulayPow d a < macaulayPow d b := by
  cases d with
  | zero => omega
  | succ e => exact macaulayPow_strictMono e h

theorem macaulayPow_add_add_le_macaulayPow_add_of_le_add (d x y u v : ℕ) (hd : 1 ≤ d)
    (hx : x ≤ u + v)
    (hu : macaulayPow d u + y ≤ macaulayPow d y)
    (hv : macaulayPow (d + 1) v + x ≤ macaulayPow (d + 1) x) :
    macaulayPow (d + 1) x + (x + y) ≤ macaulayPow (d + 1) (x + y) := by
  have cover := (gap_iff hd).mp hv
  have le := cover.2.trans (macaulayPow_mono d (show x - v ≤ u by omega))
  exact (gap_iff hd).mpr ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; omega⟩

end Nat

namespace Nat.Macaulay

/-- Pascal's identity also describes the right endpoint of a block,
provided that the lower degree is positive. -/
private theorem closed_block (d k r : ℕ) (hk : d + 1 ≤ k) (hr : r ≤ k.choose (d + 1)) :
    macaulayPow (d + 2) (k.choose (d + 2) + r) =
      (k + 1).choose (d + 3) + macaulayPow (d + 1) r := by
  rcases hr.eq_or_lt with same | less
  · rw [same, add_comm (k.choose (d + 2)), ← Nat.choose_succ_succ' k (d + 1),
      macaulayPow_succ_choose (d + 1) (k + 1) (by omega), macaulayPow_succ_choose d k (by omega),
      Nat.choose_succ_succ' (k + 1) (d + 2), add_comm]
  · exact block (d + 1) _ _ less

/-- Concentrate two summands, keeping each at most the block boundary. -/
private def Packed (d : ℕ) : Prop :=
  ∀ k a b u v : ℕ, a ≤ k.choose d → b ≤ k.choose d → u ≤ k.choose d →
    a + b = u + v → (u = k.choose d ∨ v = 0) →
    macaulayPow d a + macaulayPow d b ≤ macaulayPow d u + macaulayPow d v

private theorem packed_of_transfer (d : ℕ)
    (step : ∀ k a b : ℕ, b ≤ a → a < k.choose d → 0 < b →
      ∃ c e : ℕ, a < c ∧ c ≤ k.choose d ∧ c + e = a + b ∧
        macaulayPow d a + macaulayPow d b ≤ macaulayPow d c + macaulayPow d e) :
    Packed d := by
  intro k a b u v ha hb hu sum stop
  have ordered (x y : ℕ) (le : y ≤ x) (bound : x ≤ k.choose d) (total : x + y = u + v) :
      macaulayPow d x + macaulayPow d y ≤ macaulayPow d u + macaulayPow d v := by
    induction y using Nat.strong_induction_on generalizing x with
    | ind y ih =>
      by_cases done : x = k.choose d ∨ y = 0
      · rw [show x = u by omega, show y = v by omega]
      obtain ⟨c, e, up, fits, mass, growth⟩ := step k x y le (by omega) (by omega)
      exact growth.trans (ih e (by omega) c (by omega) fits (mass.trans total))
  rcases le_total b a with le | le
  · exact ordered a b le ha sum
  · rw [add_comm (macaulayPow d a)]
    exact ordered b a le hb ((add_comm b a).trans sum)

/-- One transfer consists of combining two offsets in the previous degree.
Using the preceding block at a positive right endpoint ensures progress. -/
private theorem packed (d : ℕ) : Packed (d + 1) := by
  induction d with
  | zero =>
    apply packed_of_transfer
    intro k a b le lt pos
    refine ⟨a + 1, b - 1, by omega, by omega, by omega, ?_⟩
    have jump (x : ℕ) : macaulayPow 1 (x + 1) = x + 1 + macaulayPow 1 x := by
      rw [macaulayPow_one, macaulayPow_one, Nat.choose_succ_succ' (x + 1) 1,
        Nat.choose_one_right]
    have right := jump (b - 1)
    rw [Nat.sub_add_cancel pos] at right
    rw [jump a]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
  | succ d ih =>
    apply packed_of_transfer
    intro k a b le lt pos
    let m := top (d + 1) a
    let l := top (d + 1) (b - 1)
    let x := rem (d + 1) a
    let y := rem (d + 1) (b - 1) + 1
    let cap := m.choose (d + 1)
    have ml : l ≤ m := top_mono _ (by omega)
    have lm : d + 1 ≤ l := d_le_top _ _
    have mk : m < k := top_lt_of_lt_choose (d + 1) _ _ lt
    have xa : a = m.choose (d + 2) + x := (rem_add_choose _ _).symm.trans (add_comm _ _)
    have yb : b = l.choose (d + 2) + y := by
      have := rem_add_choose (d + 1) (b - 1)
      change rem (d + 1) (b - 1) + l.choose (d + 2) = b - 1 at this
      omega
    have xb : x < cap := rem_lt _ _
    have yl : y ≤ l.choose (d + 1) := rem_lt _ _
    have yc : y ≤ cap := yl.trans (Nat.choose_le_choose _ ml)
    let u := min cap (x + y)
    let v := x + y - u
    have uc : u ≤ cap := min_le_left _ _
    have ux : x < u := by omega
    have vl : v ≤ l.choose (d + 1) := by omega
    have gain := ih m x y u v xb.le yc uc (by omega) (by omega)
    refine ⟨m.choose (d + 2) + u, l.choose (d + 2) + v, by omega, ?_, by omega, ?_⟩
    · have next := Nat.choose_le_choose (d + 2) (show m + 1 ≤ k from mk)
      rw [Nat.choose_succ_succ' m (d + 1)] at next
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    · rw [xa, yb, closed_block d m x (lm.trans ml) xb.le, closed_block d l y lm yl,
        closed_block d m u (lm.trans ml) uc, closed_block d l v lm vl]
      omega

/-- A slice bounded by the current level and by growth in one lower degree
fits in the increase of the raised total. -/
theorem slice_step (d : ℕ) (a b : ℕ) :
    macaulayPow (d + 2) a + min (a + b) (macaulayPow (d + 1) b) ≤
      macaulayPow (d + 2) (a + b) := by
  induction d using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    by_cases covers : a + b ≤ macaulayPow (d + 1) b
    · rw [min_eq_left covers]
      exact (gap_iff (Nat.succ_pos d)).mpr
        ⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩
    rw [min_eq_right (le_of_not_ge covers)]
    have start : d + 2 ≤ top (d + 1) (a + b) := by
      rw [cuts, Nat.choose_self]
      omega
    obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero
      (show top (d + 1) (a + b) ≠ 0 by omega)
    change top (d + 1) (a + b) = k + 1 at eq
    have hk : d + 1 ≤ k := by omega
    let r := rem (d + 1) (a + b)
    have parts : a + b = (k + 1).choose (d + 2) + r := by
      rw [← eq]
      symm
      rw [add_comm]
      exact rem_add_choose _ _
    have hr : r < (k + 1).choose (d + 1) := by
      rw [← eq]
      exact rem_lt _ _
    have small : b < (k + 1).choose (d + 1) := by
      apply (macaulayPow_strictMono d).lt_iff_lt.mp
      rw [macaulayPow_succ_choose d (k + 1) (by omega), ← eq]
      exact (lt_of_not_ge covers).trans (interval _ _).2.1
    have value := block (d + 1) _ _ hr
    rw [← parts] at value
    rw [value]
    by_cases atTop : (k + 1).choose (d + 2) ≤ a
    · let x := a - (k + 1).choose (d + 2)
      have gain := packed d (k + 1) x b r 0 (by omega) small.le hr.le (by omega) (.inr rfl)
      rw [macaulayPow_zero_right] at gain
      rw [show a = (k + 1).choose (d + 2) + x by omega, block (d + 1) _ x (by omega)]
      omega
    have split := Nat.choose_succ_succ' k (d + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at split
    rw [Nat.choose_succ_succ' (k + 1) (d + 2)]
    by_cases short : b ≤ k.choose (d + 1)
    · let x := a - k.choose (d + 2)
      have hx : x < k.choose (d + 1) := by omega
      have gain := packed d k x b (k.choose (d + 1)) r hx.le short le_rfl (by omega) (.inl rfl)
      rw [macaulayPow_succ_choose d k (by omega)] at gain
      rw [show a = k.choose (d + 2) + x by omega, block (d + 1) k x hx]
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega
    let t := b - k.choose (d + 1)
    have ht : t < k.choose d := by
      rw [Nat.choose_succ_succ' k d] at small
      omega
    have bv : macaulayPow (d + 1) b = (k + 1).choose (d + 2) + macaulayPow d t := by
      rw [show b = k.choose (d + 1) + t by omega, block d k t ht]
    have carry : t ≤ r ∧ macaulayPow (d + 1) (r - t) + macaulayPow d t ≤
        macaulayPow (d + 1) r := by
      cases d with
      | zero =>
        rw [Nat.choose_zero_right] at ht
        omega
      | succ e =>
        have lo := le_macaulayPow e t
        have size := ih e (by omega) (r - t) t
        rw [Nat.sub_add_cancel (show t ≤ r by omega), min_eq_right (by omega)] at size
        exact ⟨by omega, size⟩
    rw [show a = k.choose (d + 2) + (r - t) by omega, block (d + 1) k (r - t) (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem slice_one (a b : ℕ) (hb : 0 < b) :
    macaulayPow 1 a + (a + b) ≤ macaulayPow 1 (a + b) := by
  have inc := macaulayPow_mono 1 (show a ≤ a + b - 1 by omega)
  rw [macaulayPow_one, macaulayPow_one, Nat.sub_add_cancel (show 1 ≤ a + b by omega)] at inc
  rw [macaulayPow_one, macaulayPow_one, Nat.choose_succ_succ' (a + b) 1, Nat.choose_one_right]
  simp only [Nat.reduceAdd]
  omega

end Nat.Macaulay

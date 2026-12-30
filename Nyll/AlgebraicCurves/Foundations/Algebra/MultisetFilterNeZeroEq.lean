/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! # Rigidity of products of power differences

Positive powers determine every finitely supported linear combination of evaluations
away from zero. Multiplicative differences turn products into such functionals.
The smallest observable radius detects contracting factors. Once every modulus is
greater than one, point tests on successive innermost circles recover the factors.
-/

@[expose] public section

namespace Multiset.PowerTest

open Function

private noncomputable def step (z : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := f x - f (z * x)

private instance : LeftCommutative step := by
  constructor
  intro a b f
  funext x
  unfold step
  rw [mul_left_comm b a x]
  ring

private noncomputable def diff (s : Multiset ℂ) (f : ℂ → ℂ) : ℂ → ℂ := s.foldr step f

private theorem recDiff (z : ℂ) (s : Multiset ℂ) (f : ℂ → ℂ) (x : ℂ) :
    diff (z ::ₘ s) f x = diff s f x - diff s f (z * x) := by
  rw [diff, foldr_cons]
  rfl

private theorem linearDiff (s : Multiset ℂ) (f g : ℂ → ℂ) (a : ℂ) (x : ℂ) :
    diff s (fun y => f y - a * g y) x = diff s f x - a * diff s g x := by
  induction s using Multiset.induction generalizing x with
  | empty => rfl
  | cons z s ih =>
    rw [recDiff, ih, ih, recDiff, recDiff]
    ring

private theorem characterDiff (s : Multiset ℂ) (f : ℂ → ℂ)
    (hf : ∀ a b, f (a * b) = f a * f b) (x : ℂ) :
    diff s f x = f x * (s.map fun z => 1 - f z).prod := by
  induction s using Multiset.induction generalizing x with
  | empty => exact (mul_one _).symm
  | cons z s ih =>
    rw [recDiff, ih, ih, hf, map_cons, prod_cons]
    ring

private theorem samples (s : Multiset ℂ) (x : ℂ) :
    ∃ U : Finset ℂ, ∀ f : ℂ → ℂ, (∀ y ∈ U, f y = 0) → diff s f x = 0 := by
  classical
  induction s using Multiset.induction generalizing x with
  | empty => exact ⟨{x}, fun _ h => h x (Finset.mem_singleton_self _)⟩
  | cons z s ih =>
    obtain ⟨U, hu⟩ := ih x
    obtain ⟨V, hv⟩ := ih (z * x)
    refine ⟨U ∪ V, fun f h => ?_⟩
    rw [recDiff, hu f (fun y hy => h y (Finset.mem_union_left _ hy)),
      hv f (fun y hy => h y (Finset.mem_union_right _ hy)), sub_zero]

/-- Eliminate one evaluation point by multiplying the test by a linear polynomial. -/
private theorem eliminate (U : Finset ℂ) (A : (ℂ → ℂ) → ℂ)
    (linear : ∀ f g a, A (fun x => f x - a * g x) = A f - a * A g)
    (locality : ∀ f, (∀ x ∈ U, f x = 0) → A f = 0)
    (powers : ∀ n : ℕ, 0 < n → A (fun x => x ^ n) = 0)
    (f : ℂ → ℂ) (zero : f 0 = 0) : A f = 0 := by
  classical
  induction U using Finset.induction_on generalizing A f with
  | empty => exact locality f fun x hx => (Finset.notMem_empty x hx).elim
  | @insert z U _ ih =>
    let B := fun g : ℂ → ℂ => A (fun x => x * g x - z * g x)
    have linB : ∀ g k a, B (fun x => g x - a * k x) = B g - a * B k := by
      intro g k a
      unfold B
      rw [← linear]
      apply congrArg A
      funext x
      ring
    have locB : ∀ g, (∀ x ∈ U, g x = 0) → B g = 0 := by
      intro g hg
      apply locality
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact sub_self _
      rw [hg x h, mul_zero, mul_zero, sub_zero]
    have powB : ∀ n : ℕ, 0 < n → B (fun x => x ^ n) = 0 := by
      intro n hn
      unfold B
      rw [linear, powers n hn, mul_zero, sub_zero]
      simpa only [pow_succ'] using powers (n + 1) (Nat.succ_pos _)
    let a := f z / z
    let g := fun x => (f x - a * x ^ 1) / (x - z)
    have gz : g 0 = 0 := by
      simp only [g, zero, pow_one, mul_zero, sub_zero, zero_div]
    have val := ih B linB locB powB g gz
    have eq : (fun x => f x - a * x ^ 1) = fun x => x * g x - z * g x := by
      funext x
      rw [← sub_mul]
      by_cases hx : x = z
      · subst x
        rw [sub_self, zero_mul, pow_one]
        by_cases hz : z = 0
        · rw [hz, zero, mul_zero, sub_zero]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hz).symm
      exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hx)).symm
    unfold B at val
    rw [← eq, linear, powers 1 Nat.one_pos, mul_zero, sub_zero] at val
    exact val

private theorem test {s t : Multiset ℂ}
    (h : ∀ n : ℕ, 0 < n →
      (s.map fun z => 1 - z ^ n).prod = (t.map fun z => 1 - z ^ n).prod)
    (f : ℂ → ℂ) (zero : f 0 = 0) : diff s f 1 = diff t f 1 := by
  classical
  obtain ⟨U, hu⟩ := samples s 1
  obtain ⟨V, hv⟩ := samples t 1
  apply sub_eq_zero.mp
  refine eliminate (U ∪ V) (fun g => diff s g 1 - diff t g 1) ?_ ?_ ?_ f zero
  · intro g k a
    rw [linearDiff, linearDiff]
    ring
  · intro g hg
    rw [hu g (fun y hy => hg y (Finset.mem_union_left _ hy)),
      hv g (fun y hy => hg y (Finset.mem_union_right _ hy)), sub_zero]
  · intro n hn
    rw [characterDiff s (fun x => x ^ n) (fun a b => mul_pow a b n),
      characterDiff t (fun x => x ^ n) (fun a b => mul_pow a b n), h n hn, sub_self]

private noncomputable def circle (r : ℝ) (x : ℂ) : ℂ := if ‖x‖ = r then 1 else 0

private theorem inner (s : Multiset ℂ) (hs : ∀ z ∈ s, z ≠ 0 ∧ ‖z‖ ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (∀ z ∈ s, r ≤ ‖z‖) ∧
      ∀ x : ℂ, 0 < ‖x‖ → ∀ a, a ≤ r * ‖x‖ →
        (diff s (circle a) x ≠ 0 ↔ a = r * ‖x‖) := by
  induction s using Multiset.induction with
  | empty =>
    refine ⟨1, zero_lt_one, le_rfl, fun _ h => (notMem_zero _ h).elim, fun x _ a _ => ?_⟩
    change circle a x ≠ 0 ↔ _
    rw [one_mul]
    by_cases e : ‖x‖ = a
    · rw [circle, ite_eq_left e]
      exact iff_of_true one_ne_zero e.symm
    rw [circle, ite_eq_right e]
    exact iff_of_false (not_not.mpr rfl) (Ne.symm e)
  | cons z s ih =>
    obtain ⟨nz, ne⟩ := hs z (mem_cons_self _ _)
    have pos := norm_pos_iff.mpr nz
    obtain ⟨r, hr, hr1, below, edge⟩ := ih fun x h => hs x (mem_cons_of_mem h)
    rcases ne.lt_or_gt with lo | hi
    · have less := mul_lt_of_lt_one_right hr lo
      refine ⟨r * ‖z‖, mul_pos hr pos, less.le.trans hr1, ?_, ?_⟩
      · intro y hy
        rcases mem_cons.mp hy with rfl | mem
        · exact mul_le_of_le_one_left pos.le hr1
        exact less.le.trans (below y mem)
      intro x hx a ha
      have cut := ha.trans_lt (mul_lt_mul_of_pos_right less hx)
      have off := not_not.mp (mt (edge x hx a cut.le).mp cut.ne)
      rw [recDiff, off, zero_sub, neg_ne_zero, edge (z * x) (by rw [norm_mul]; exact mul_pos pos hx)
        a (by rw [norm_mul, ← mul_assoc]; exact ha), norm_mul, mul_assoc]
    · refine ⟨r, hr, hr1, ?_, ?_⟩
      · intro y hy
        exact (mem_cons.mp hy).elim (fun e => e.symm ▸ hr1.trans hi.le) (below y)
      intro x hx a ha
      have bigger : ‖x‖ < ‖z * x‖ := by
        rw [norm_mul]
        exact lt_mul_of_one_lt_left hx hi
      have cut := ha.trans_lt (mul_lt_mul_of_pos_left bigger hr)
      have off := not_not.mp (mt (edge _ (hx.trans bigger) a cut.le).mp cut.ne)
      rw [recDiff, off, sub_zero, edge _ hx _ ha]


private theorem outside {r : ℝ} (f : ℂ → ℂ) (cut : ∀ y, r < ‖y‖ → f y = 0)
    (s : Multiset ℂ) (hs : ∀ z ∈ s, 1 < ‖z‖) (x : ℂ) (hx : r < ‖x‖) :
    diff s f x = 0 := by
  induction s using Multiset.induction generalizing x with
  | empty => exact cut _ hx
  | cons z s ih =>
    have tail := ih (hs := fun y hy => hs y (mem_cons_of_mem hy))
    have grow : ‖x‖ ≤ ‖z * x‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (hs z (mem_cons_self _ _)).le
    rw [recDiff, tail _ hx, tail _ (hx.trans_le grow), sub_zero]

private theorem expanding {s t : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0)
    (ht : ∀ z ∈ t, 1 < ‖z‖)
    (h : ∀ n : ℕ, 0 < n →
      (s.map fun z => 1 - z ^ n).prod = (t.map fun z => 1 - z ^ n).prod) :
    ∀ z ∈ s, 1 < ‖z‖ := by
  let f : ℂ → ℂ := fun z => (‖z‖ : ℂ)
  have mul : ∀ a b, f (a * b) = f a * f b := fun a b => by
    simp only [f, norm_mul, Complex.ofReal_mul]
  have same := test h f (by simp only [f, norm_zero, Complex.ofReal_zero])
  rw [characterDiff s f mul, characterDiff t f mul] at same
  have one : f 1 = 1 := by simp only [f, norm_one, Complex.ofReal_one]
  rw [one, one_mul, one_mul] at same
  have good : (s.map fun z => 1 - f z).prod ≠ 0 := by
    rw [same]
    apply prod_ne_zero
    intro bad
    obtain ⟨y, hy, e⟩ := mem_map.mp bad
    exact (ht y hy).ne (Complex.ofReal_injective (Complex.ofReal_one.trans (sub_eq_zero.mp e)))
  have off : ∀ z ∈ s, z ≠ 0 ∧ ‖z‖ ≠ 1 := by
    intro z hz
    refine ⟨hs z hz, fun bad => good ?_⟩
    obtain ⟨u, rfl⟩ := exists_cons_of_mem hz
    have val : f z = 1 := by simp only [f, bad, Complex.ofReal_one]
    rw [map_cons, prod_cons, val, sub_self, zero_mul]
  obtain ⟨r, hr, hr1, bound, edge⟩ := inner s off
  have equal : r = 1 := by
    by_contra bad
    have edgeOne := edge 1 (by rw [norm_one]; exact zero_lt_one) r
      (by rw [norm_one, mul_one])
    have zero : circle r 0 = 0 := by rw [circle, norm_zero, ite_eq_right hr.ne]
    rw [test h _ zero, outside (r := r) (circle r) (fun y hy => by rw [circle, ite_eq_right hy.ne'])
      t ht 1 (by rw [norm_one]; exact lt_of_le_of_ne hr1 bad)] at edgeOne
    exact edgeOne.mpr (by rw [norm_one, mul_one]) rfl
  exact fun z hz => lt_of_le_of_ne (equal ▸ bound z hz) (off z hz).2.symm

private theorem atPoint (w : ℂ) (hw : 1 < ‖w‖) (s : Multiset ℂ)
    (low : ∀ z ∈ s, ‖w‖ ≤ ‖z‖) :
    diff s (fun x => if x = w then 1 else 0) 1 = -(s.count w : ℂ) := by
  induction s using Multiset.induction with
  | empty =>
    have ne : (1 : ℂ) ≠ w := fun e => hw.ne (norm_one.symm.trans (congrArg norm e))
    change (if (1 : ℂ) = w then (1 : ℂ) else 0) = _
    rw [ite_eq_right ne, count_zero, Nat.cast_zero, neg_zero]
  | cons z s ih =>
    have hz := low z (mem_cons_self _ _)
    have tail : ∀ a ∈ s, ‖w‖ ≤ ‖a‖ := fun _ ha => low _ (mem_cons_of_mem ha)
    let f : ℂ → ℂ := fun x => if x = w then 1 else 0
    have atZ : diff s f z = f z := by
      have aux : ∀ u : Multiset ℂ, (∀ a ∈ u, ‖w‖ ≤ ‖a‖) → diff u f z = f z := by
        intro u
        induction u using Multiset.induction with
        | empty => exact fun _ => rfl
        | cons a u ih' =>
          intro l
          have sub : ∀ b ∈ u, ‖w‖ ≤ ‖b‖ := fun _ hb => l _ (mem_cons_of_mem hb)
          have large : ‖w‖ < ‖a * z‖ := by
            rw [norm_mul]
            exact hz.trans_lt (lt_mul_of_one_lt_left (zero_lt_one.trans (hw.trans_le hz))
              (hw.trans_le (l a (mem_cons_self _ _))))
          have vanish : ∀ x, ‖w‖ < ‖x‖ → f x = 0 := by
            intro x hx
            exact ite_eq_right (fun e => hx.ne (congrArg norm e.symm))
          rw [recDiff, ih' sub, outside f vanish u (fun _ hb => hw.trans_le (sub _ hb)) _ large,
            sub_zero]
      exact aux s tail
    rw [recDiff, ih tail, mul_one, atZ]
    by_cases same : w = z
    · subst z
      rw [count_cons_self, Nat.cast_add, Nat.cast_one, show f w = 1 from ite_eq_left rfl]
      ring
    rw [count_cons_of_ne same, show f z = 0 from ite_eq_right (Ne.symm same), sub_zero]

private theorem cancel (k : ℕ) (s t : Multiset ℂ) (size : s.card + t.card ≤ k)
    (hs : ∀ z ∈ s, 1 < ‖z‖) (ht : ∀ z ∈ t, 1 < ‖z‖)
    (h : ∀ n : ℕ, 0 < n →
      (s.map fun z => 1 - z ^ n).prod = (t.map fun z => 1 - z ^ n).prod) : s = t := by
  induction k generalizing s t with
  | zero =>
    have a : s.card = 0 := by omega
    have b : t.card = 0 := by omega
    exact (card_eq_zero.mp a).trans (card_eq_zero.mp b).symm
  | succ k ih =>
    by_cases live : (s + t).toFinset.Nonempty
    · obtain ⟨w, hw, least⟩ := Finset.exists_min_image _ (fun x : ℂ => ‖x‖) live
      have mem := mem_add.mp (mem_toFinset.mp hw)
      have pos := mem.elim (hs w) (ht w)
      have ne : (0 : ℂ) ≠ w := fun e => by
        rw [← e, norm_zero] at pos
        exact (not_lt.mpr zero_le_one) pos
      have m := test h (fun x => if x = w then 1 else 0) (ite_eq_right ne)
      rw [atPoint w pos s (fun x hx => least x (mem_toFinset.mpr (mem_add.mpr (.inl hx)))),
        atPoint w pos t (fun x hx => least x (mem_toFinset.mpr (mem_add.mpr (.inr hx)))),
        neg_inj, Nat.cast_inj] at m
      have both : w ∈ s ↔ w ∈ t := by rw [← count_pos, ← count_pos, m]
      obtain ⟨u, rfl⟩ := exists_cons_of_mem (mem.elim id both.mpr)
      obtain ⟨v, rfl⟩ := exists_cons_of_mem (both.mp (mem_cons_self w u))
      rw [card_cons, card_cons] at size
      refine congrArg (cons w) (ih u v (by omega) (fun _ ha => hs _ (mem_cons_of_mem ha))
        (fun _ ha => ht _ (mem_cons_of_mem ha)) ?_)
      intro n hn
      have eq := h n hn
      rw [map_cons, map_cons, prod_cons, prod_cons] at eq
      refine mul_left_cancel₀ ?_ eq
      intro e
      have a := congrArg norm (sub_eq_zero.mp e)
      rw [norm_one, norm_pow] at a
      exact (one_lt_pow₀ pos hn.ne').ne a
    · have empty : s + t = 0 := eq_zero_of_forall_notMem fun x hx =>
        live ⟨x, mem_toFinset.mpr hx⟩
      have sizeZero := congrArg Multiset.card empty
      rw [card_add, card_zero] at sizeZero
      exact (card_eq_zero.mp (show s.card = 0 by omega)).trans
        (card_eq_zero.mp (show t.card = 0 by omega)).symm

theorem _root_.Multiset.filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq
    (s t : Multiset ℂ) (c : ℝ) (hc : 1 < c) (ht : ∀ z ∈ t, ‖z‖ = c)
    (h : ∀ n : ℕ, 0 < n →
      (s.map fun z => 1 - z ^ n).prod = (t.map fun z => 1 - z ^ n).prod) :
    s.filter (fun z => z ≠ 0) = t := by
  have ht' : ∀ z ∈ t, 1 < ‖z‖ := fun z hz => hc.trans_eq (ht z hz).symm
  have h' : ∀ n : ℕ, 0 < n →
      ((s.filter fun z => z ≠ 0).map fun z => 1 - z ^ n).prod =
        (t.map fun z => 1 - z ^ n).prod := by
    intro n hn
    rw [← h n hn]
    clear h
    induction s using Multiset.induction with
    | empty => rfl
    | cons z s ih =>
      by_cases nz : z ≠ 0
      · rw [filter_cons_of_pos (p := fun x => x ≠ 0) _ nz, map_cons, prod_cons, ih,
          map_cons, prod_cons]
      rw [filter_cons_of_neg (p := fun x => x ≠ 0) _ nz, ih, map_cons, prod_cons, not_not.mp nz,
        zero_pow hn.ne', sub_zero, one_mul]
  exact cancel _ _ _ le_rfl (expanding (fun _ hz => (mem_filter.mp hz).2) ht' h') ht' h'

end Multiset.PowerTest

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Multiset_filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq.P2mRigid

theorem poly_eq (P Q : Polynomial ℂ) (hP : P.Monic) (hQ : Q.Monic) (hP0 : P.eval 0 ≠ 0)
    (c : ℝ) (hc : 1 < c) (hQr : ∀ z ∈ Q.roots, ‖z‖ = c)
    (h : ∀ n : ℕ, 0 < n →
      (P.roots.map fun z => 1 - z ^ n).prod = (Q.roots.map fun z => 1 - z ^ n).prod) :
    P = Q := by
  have roots := Multiset.filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq
    P.roots Q.roots c hc hQr h
  have keep : ∀ z ∈ P.roots, z ≠ 0 := by
    intro z hz eq
    subst z
    exact hP0 ((Polynomial.mem_roots hP.ne_zero).mp hz).eq_zero
  rw [Multiset.filter_eq_self.mpr keep] at roots
  exact ((IsAlgClosed.splits P).eq_prod_roots_of_monic hP).trans (by
    rw [roots]
    exact ((IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ).symm)

end Multiset_filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq.P2mRigid
end AlgebraicCurves.Foundations.Algebra.Proofs

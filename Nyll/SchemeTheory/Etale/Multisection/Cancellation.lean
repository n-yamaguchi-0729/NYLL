/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.Multisection.Generators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Cancelling the highest coefficients of a numerator

Let `S` be a subalgebra containing `x` and `w = 1 - x*c`, where `c` need not
belong to `S` but `w*c` does. Reduce `w^N` modulo `x^N` in a finite
`R[x]`-algebra inside `S`. For any fixed `L`, the top `L` coefficients of
these remainders live in a single noetherian module. A dependence lets us
cancel them, while keeping a numerator congruent to one modulo `x` whose
product with `c^N` still belongs to `S`.
-/

@[expose] public section

open Submodule
open scoped Pointwise

namespace Algebra.EtaleMultisection

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable {x b c : B} {V : Submodule R B} {S : Subalgebra R B} {L n d k : ℕ}

private lemma exists_mem_earlier_span [IsNoetherianRing R]
    (hV : V.FG) (s : ℕ → B) (hs : ∀ n, s n ∈ V) :
    ∃ n, s n ∈ span R (s '' Set.Iio n) := by
  let F (i : ℕ) := span R (s '' Set.Iio i)
  have hF : Monotone F := fun _ _ hij =>
    span_mono (Set.image_mono (Set.Iio_subset_Iio hij))
  have hle : (⨆ i, F i) ≤ V := by
    refine iSup_le fun i => span_le.mpr ?_
    rintro _ ⟨j, _, rfl⟩
    exact hs j
  obtain ⟨n, hn⟩ := exists_le_stage (hV.of_le hle) hF le_rfl
  exact ⟨n, hn (le_iSup F (n + 1) <| subset_span ⟨n, Nat.lt_succ_self _, rfl⟩)⟩

/-- Split off the block of `L` coefficients just below the power `x^(n+L)`. -/
private lemma split_power (h1 : (1 : B) ∈ V) (hb : b ∈ V)
    (hm : V * V ≤ piece x V d) (hx : x ∈ S) (hV : V ≤ S.toSubmodule)
    (n L m : ℕ) :
    ∃ a ∈ piece x V n, ∃ s ∈ piece x V L, ∃ e ∈ S,
      b ^ m = (a + x ^ n * s) + x ^ (n + L) * e := by
  have hb' : b ∈ piece x V 1 := by rwa [piece_one]
  have h1' : (1 : B) ∈ piece x V 1 := by rwa [piece_one]
  have h := pow_mul_mem_piece hm hb' h1' m
  rw [mul_one] at h
  have h' := piece_mono x V (Nat.le_add_left (m * (1 + d) + 1) (n + L)) h
  rw [piece_add x V (n + L), piece_add x V n L] at h'
  obtain ⟨r, hr, t, ht, he⟩ := mem_sup.mp h'
  obtain ⟨e, heS, rfl⟩ := (mem_smul_pointwise_iff_exists ..).mp ht
  obtain ⟨a, ha, s', hs', rfl⟩ := mem_sup.mp hr
  obtain ⟨s, hs, rfl⟩ := (mem_smul_pointwise_iff_exists ..).mp hs'
  exact ⟨a, ha, s, hs, e, piece_le hx hV _ heS, he.symm⟩

private lemma exists_remainder (h1 : (1 : B) ∈ V) (hb : b ∈ V)
    (hm : V * V ≤ piece x V d) (hx : x ∈ S) (hV : V ≤ S.toSubmodule)
    (hc : 1 - b ^ k = x * c) (hbc : b ^ k * c ∈ S) (hL : 0 < L) (n : ℕ) :
    ∃ a ∈ piece x V n, ∃ s ∈ piece x V L,
      x ∣ 1 - (a + x ^ n * s) ∧ (a + x ^ n * s) * c ^ (n + L) ∈ S := by
  obtain ⟨a, ha, s, hs, e, he, heq⟩ := split_power h1 hb hm hx hV n L (k * (n + L))
  rw [pow_mul] at heq
  have hxc : x * c ∈ S := by
    rw [← hc]
    exact S.sub_mem S.one_mem (S.pow_mem (hV hb) k)
  refine ⟨a, ha, s, hs, ?_, ?_⟩
  · have hw : x ∣ 1 - b ^ k := ⟨c, hc⟩
    have hpow := hw.trans (one_sub_dvd_one_sub_pow _ (n + L))
    rw [heq, ← sub_sub] at hpow
    simpa only [sub_add_cancel] using
      dvd_add hpow (dvd_mul_of_dvd_left (dvd_pow_self x (by omega : n + L ≠ 0)) e)
  · rw [eq_sub_of_add_eq heq.symm, sub_mul, ← mul_pow,
      mul_right_comm (_ ^ _) e, ← mul_pow]
    exact S.sub_mem (S.pow_mem hbc _) (S.mul_mem (S.pow_mem hxc _) he)

private lemma exists_correction {a s : ℕ → B}
    (ha : ∀ i, a i ∈ piece x V i) (hxc : x * c ∈ S)
    (hs : ∀ i, (a i + x ^ i * s i) * c ^ (i + L) ∈ S)
    {t : B} (ht : t ∈ span R (s '' Set.Iio n)) :
    ∃ y ∈ piece x V n, x ∣ y + x ^ n * t ∧ (y + x ^ n * t) * c ^ (n + L) ∈ S := by
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    have hi' : i < n := hi
    obtain ⟨j, hj, rfl⟩ : ∃ j, 0 < j ∧ n = j + i :=
      ⟨n - i, by omega, by omega⟩
    refine ⟨_, shift_mem_piece (ha i) j, ?_⟩
    rw [pow_add, mul_assoc, ← mul_add, add_assoc j i, pow_add, mul_mul_mul_comm, ← mul_pow]
    exact ⟨dvd_mul_of_dvd_left (dvd_pow_self x hj.ne') _,
      S.mul_mem (S.pow_mem hxc j) (hs i)⟩
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [mul_zero, add_zero, zero_mul]
    exact ⟨dvd_zero _, S.zero_mem⟩
  | add z z' _ _ ih ih' =>
    obtain ⟨y, hy, hd, hm⟩ := ih
    obtain ⟨y', hy', hd', hm'⟩ := ih'
    refine ⟨y + y', add_mem hy hy', ?_⟩
    rw [mul_add, add_add_add_comm, add_mul]
    exact ⟨dvd_add hd hd', S.add_mem hm hm'⟩
  | smul r z _ ih =>
    obtain ⟨y, hy, hd, hm⟩ := ih
    refine ⟨r • y, smul_mem _ _ hy, ?_⟩
    rw [mul_smul_comm, ← smul_add, smul_mul_assoc]
    exact ⟨by rw [Algebra.smul_def]; exact dvd_mul_of_dvd_right hd _, S.smul_mem hm _⟩

/-- A numerator `r` of arbitrarily prescribed degree saving `L` at infinity,
retaining both its residue and the denominator-clearing property. -/
theorem exists_low_degree_numerator [IsNoetherianRing R]
    (h1 : (1 : B) ∈ V) (hb : b ∈ V) (hm : V * V ≤ piece x V d)
    (hx : x ∈ S) (hV : V ≤ S.toSubmodule) (hfg : V.FG)
    (hc : 1 - b ^ k = x * c) (hbc : b ^ k * c ∈ S) (hL : 0 < L) :
    ∃ n, ∃ r ∈ piece x V n, x ∣ 1 - r ∧ r * c ^ (n + L) ∈ S := by
  choose a ha s hs h using exists_remainder h1 hb hm hx hV hc hbc hL
  obtain ⟨n, hn⟩ := exists_mem_earlier_span (fg_piece x hfg L) s hs
  have hxc : x * c ∈ S := by
    rw [← hc]
    exact S.sub_mem S.one_mem (S.pow_mem (hV hb) k)
  obtain ⟨y, hy, hd, hy'⟩ := exists_correction ha hxc (fun i => (h i).2) hn
  refine ⟨n, a n - y, sub_mem (ha n) hy, ?_, ?_⟩
  · rw [show 1 - (a n - y) = 1 - (a n + x ^ n * s n) + (y + x ^ n * s n) by ring]
    exact dvd_add (h n).1 hd
  · simpa only [← sub_mul, add_sub_add_right_eq_sub] using S.sub_mem (h n).2 hy'

end Algebra.EtaleMultisection

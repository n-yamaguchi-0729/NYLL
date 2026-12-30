/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Tactic.Linarith

/-!
# Bounding degrees in a finite algebra over a polynomial ring

For a finite set of module generators spanning `V` over the ground ring, the
`n`th piece is the sum of the first `n` translates of `V` by powers of `x`.
One bound on products of generators controls all products. We will also need
the determinant trick after a change of coefficients.
-/

@[expose] public section

open Submodule
open scoped Pointwise

namespace Algebra.EtaleMultisection

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Sums of multiples of `1,x,…,x^(n-1)` with coefficients in `V`. -/
def piece (x : B) (V : Submodule R B) : ℕ → Submodule R B
  | 0 => ⊥
  | n + 1 => V ⊔ x • piece x V n

variable {x : B} {V : Submodule R B} {m n d : ℕ}

/-- Split the first `m+n` powers into two consecutive intervals. -/
lemma piece_add (x : B) (V : Submodule R B) (m n : ℕ) :
    piece x V (m + n) = piece x V m ⊔ x ^ m • piece x V n := by
  induction m with
  | zero => rw [zero_add, piece, pow_zero, one_smul, bot_sup_eq]
  | succ m ih =>
    rw [Nat.succ_add, piece, ih, smul_sup', piece, pow_succ',
      mul_smul, sup_assoc]

/-- Enlarging the degree bound enlarges the submodule. -/
lemma piece_mono (x : B) (V : Submodule R B) : Monotone (piece x V) := by
  intro m n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [piece_add]
  exact le_sup_left

/-- A constant coefficient lies in degree less than one. -/
lemma piece_one (x : B) (V : Submodule R B) : piece x V 1 = V := by
  rw [piece, piece, smul_bot', sup_bot_eq]

/-- Multiplication by `x^m` raises the bound by `m`. -/
lemma shift_mem_piece {a : B} (ha : a ∈ piece x V n) (m : ℕ) :
    x ^ m * a ∈ piece x V (m + n) := by
  rw [piece_add]
  exact (le_sup_right : x ^ m • piece x V n ≤ piece x V m ⊔ _) <|
    smul_mem_pointwise_smul a (x ^ m) (piece x V n) ha

/-- Each bounded piece of a finite system of generators is finite. -/
lemma fg_piece (x : B) (hV : V.FG) (n : ℕ) : (piece x V n).FG := by
  induction n with
  | zero => exact fg_bot
  | succ n ih =>
    rw [piece, pointwise_smul_def]
    exact hV.sup (ih.map _)

/- Bounding products of two generators suffices when one factor is constant. -/
private lemma mul_mem_piece_left (h : V * V ≤ piece x V d)
    {a b : B} (ha : a ∈ V) (hb : b ∈ piece x V n) : a * b ∈ piece x V (n + d) := by
  induction n generalizing b with
  | zero =>
    rw [piece, Submodule.mem_bot] at hb
    rw [hb, mul_zero]
    exact zero_mem _
  | succ n ih =>
    rw [piece] at hb
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.mp hb
    obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists ..).mp ht
    rw [mul_add, smul_eq_mul, mul_left_comm a x]
    refine add_mem (piece_mono x V (Nat.le_add_left _ _) (mul_le.mp h _ ha _ hs)) ?_
    simpa only [pow_one, Nat.succ_add, Nat.zero_add] using shift_mem_piece (ih hv) 1

/-- A uniform bound for multiplication in the filtration. -/
lemma mul_mem_piece (h : V * V ≤ piece x V d)
    {a b : B} (ha : a ∈ piece x V m) (hb : b ∈ piece x V n) :
    a * b ∈ piece x V (m + n + d) := by
  induction m generalizing a with
  | zero =>
    rw [piece, Submodule.mem_bot] at ha
    rw [ha, zero_mul]
    exact zero_mem _
  | succ m ih =>
    rw [piece] at ha
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.mp ha
    obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists ..).mp ht
    rw [add_mul, smul_eq_mul, mul_assoc]
    refine add_mem (piece_mono x V (by omega : n + d ≤ m.succ + n + d)
      (mul_mem_piece_left h hs hb)) ?_
    simpa only [pow_one, Nat.succ_add, Nat.zero_add] using shift_mem_piece (ih hv) 1

/-- Iterated multiplication, keeping a single linear bound in the exponent. -/
lemma pow_mul_mem_piece (h : V * V ≤ piece x V d)
    {a b : B} (ha : a ∈ piece x V m) (hb : b ∈ piece x V n) (p : ℕ) :
    a ^ p * b ∈ piece x V (p * (m + d) + n) := by
  induction p with
  | zero => simpa using hb
  | succ p ih =>
    rw [pow_succ', mul_assoc, Nat.succ_mul]
    convert mul_mem_piece h ha ih using 2
    omega

/-- A finite submodule contained in an increasing union occurs in a single stage. -/
lemma exists_le_stage {U : Submodule R B} (hU : U.FG)
    {F : ℕ → Submodule R B} (hF : Monotone F) (h : U ≤ ⨆ n, F n) : ∃ n, U ≤ F n := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le _).mp ((fg_iff_compact _).mp hU)
      (Set.range F) (Set.range_nonempty F) hF.directed_le.directedOn_range
      (by rwa [sSup_range])
  exact ⟨n, hn⟩

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] [IsNoetherianRing A]

/-- The determinant trick, with a generating module containing the identity. -/
private lemma isIntegral_of_stable (M : Submodule A C) (hM : M.FG) (h1 : (1 : C) ∈ M)
    (z : C) (h : ∀ a ∈ M, z * a ∈ M) : IsIntegral A z := by
  refine IsIntegral.of_mem_of_fg (adjoin A {z}) (hM.of_le ?_) z
    (self_mem_adjoin_singleton A z)
  rw [adjoin_eq_span, ← Submonoid.powers_eq_closure, span_le]
  rintro _ ⟨k, rfl⟩
  change z ^ k ∈ M
  induction k with
  | zero => rwa [pow_zero]
  | succ k ih => rw [pow_succ']; exact h _ ih

variable [Algebra R A] [Algebra R C] [IsScalarTower R A C]

/-- If the next power on generators can be expressed in the previous powers after
extending scalars, the image of `x` is integral over the enlarged base ring. -/
lemma isIntegral_of_piece (φ : B →ₐ[R] C) (hV : V.FG) (h1 : (1 : B) ∈ V) (hn : 0 < n)
    (h : ∀ a ∈ V, φ (x ^ n * a) ∈ span A (φ '' (piece x V n : Set B))) :
    IsIntegral A (φ x) := by
  let M := span A (φ '' (piece x V n : Set B))
  have hM : M.FG := ((fg_piece x hV n).map φ.toLinearMap).span
  have hmem {a : B} (ha : a ∈ piece x V n) : φ a ∈ M :=
    subset_span ⟨a, ha, rfl⟩
  have hone : (1 : C) ∈ M := by
    rw [← map_one φ]
    apply hmem
    exact piece_mono x V hn (by rwa [piece_one])
  refine isIntegral_of_stable M hM hone _ ?_
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [← map_mul]
    have hstep : x * a ∈ piece x V (n + 1) := by
      simpa only [pow_one, add_comm 1] using shift_mem_piece ha 1
    rw [piece_add, piece_one] at hstep
    obtain ⟨s, hs, t, ht, e⟩ := mem_sup.mp hstep
    obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists ..).mp ht
    rw [← e, map_add]
    exact M.add_mem (hmem hs) (h _ hv)
  | zero => rw [mul_zero]; exact M.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact M.smul_mem a hb

/-- The relation `x^(N*p) = (t-y) u^p` makes `x` integral over the ring containing `y`
when `u = b*r` has sufficiently low degree in `x`. -/
lemma isIntegral_of_perturbation (φ : B →ₐ[R] C) (y : A) (hV : V.FG) (h1 : (1 : B) ∈ V)
    (h : V * V ≤ piece x V d) {t b r : B} (ht : t ∈ V) (hb : b ∈ V)
    (hr : r ∈ piece x V n) {p : ℕ} (hp : 0 < p)
    (he : φ x ^ ((n + (3 * d + 3)) * p) = (φ t - algebraMap A C y) * φ (b * r) ^ p) :
    IsIntegral A (φ x) := by
  have hb' : b ∈ piece x V 1 := by rwa [piece_one]
  have ht' : t ∈ piece x V 1 := by rwa [piece_one]
  have hu := mul_mem_piece h hb' hr
  have hbound : 1 + (p * (1 + n + d + d) + 1) + d ≤ (n + (3 * d + 3)) * p := by
    have : d + 2 ≤ (d + 2) * p := Nat.le_mul_of_pos_right _ hp
    rw [Nat.mul_comm p]
    nlinarith
  refine isIntegral_of_piece (n := (n + (3 * d + 3)) * p) φ hV h1
    (Nat.mul_pos (by omega) hp) ?_
  intro a ha
  have ha' : a ∈ piece x V 1 := by rwa [piece_one]
  have hv := pow_mul_mem_piece h hu ha' p
  have hv' := mul_mem_piece h ht' hv
  rw [map_mul, map_pow, he, mul_assoc, sub_mul, ← map_pow, ← map_mul,
    ← map_mul, ← Algebra.smul_def]
  refine sub_mem (subset_span ⟨_, piece_mono x V hbound hv', rfl⟩) (smul_mem _ _ ?_)
  have hle : p * (1 + n + d + d) + 1 ≤ (n + (3 * d + 3)) * p := by omega
  exact subset_span ⟨_, piece_mono x V hle hv, rfl⟩

end Algebra.EtaleMultisection

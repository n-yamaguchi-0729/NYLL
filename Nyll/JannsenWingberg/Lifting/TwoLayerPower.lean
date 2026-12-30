/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.Group
public import Nyll.JannsenWingberg.Lifting.LowerQCentral

/-! # Power maps in the lower `Q`-central series

For odd `Q`, taking a `Q`th power induces the map between adjacent two-layer quotients
used in §11 of `padic_AbsoluteGalois_Simplification.tex`. The same collection calculation
controls commutators with `Q`th powers modulo the fourth term.
-/

public section

namespace JannsenWingberg.LowerQCentral

open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem mul_pow_of_commuting_commutator {a b : G}
    (ha : Commute ⁅b, a⁆ a) (hb : Commute ⁅b, a⁆ b) (n : ℕ) :
    (a * b) ^ n = ⁅b, a⁆ ^ n.choose 2 * (a ^ n * b ^ n) := by
  let z := ⁅b, a⁆
  have hswap (m : ℕ) : b ^ m * a = z ^ m * a * b ^ m := by
    have h := hb.symm.commutatorElement_pow_left m
    change z ^ m = ⁅b ^ m, a⁆ at h
    rw [h, commutatorElement_def]
    group
  induction n with
  | zero => simp only [Nat.choose_zero_succ, pow_zero, mul_one]
  | succ m ih =>
    calc
      (a * b) ^ (m + 1) = z ^ m.choose 2 * a ^ m * (b ^ m * a) * b := by
        rw [pow_succ, ih]
        simp only [z, mul_assoc]
      _ = z ^ m.choose 2 * a ^ m * (z ^ m * a * b ^ m) * b := by rw [hswap]
      _ = (z ^ m.choose 2 * z ^ m) * ((a ^ m * a) * (b ^ m * b)) := by
        have h : Commute (a ^ m) (z ^ m) := ((ha.pow_left m).pow_right m).symm
        simp only [mul_assoc, h.left_comm]
      _ = z ^ (m + 1).choose 2 * (a ^ (m + 1) * b ^ (m + 1)) := by
        rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, pow_add, pow_succ a, pow_succ b]
        rw [pow_mul_comm z]

private theorem dvd_choose_two_of_odd {Q : ℕ} (hQ : Odd Q) : Q ∣ Q.choose 2 := by
  obtain ⟨k, hk⟩ := hQ.exists_bit1
  have hpred : Q - 1 = 2 * k := by omega
  refine ⟨k, ?_⟩
  rw [Nat.choose_two_right, hpred, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]

/-- For odd `Q`, a central commutator killed by `Q` contributes no correction to the
`Q`th power of the product. -/
theorem odd_mul_pow_of_commuting_commutator {Q : ℕ} (hQ : Odd Q)
    {a b : G} (ha : Commute ⁅b, a⁆ a) (hb : Commute ⁅b, a⁆ b) (hpow : ⁅b, a⁆ ^ Q = 1) :
    (a * b) ^ Q = a ^ Q * b ^ Q := by
  obtain ⟨k, hk⟩ := dvd_choose_two_of_odd hQ
  rw [mul_pow_of_commuting_commutator ha hb, hk, pow_mul, hpow, one_pow, one_mul]

private theorem quotient_mk_center (Q k : ℕ) {x : G} (hx : x ∈ term Q k) :
    QuotientGroup.mk' (term Q (k + 1)) x ∈ Subgroup.center (G ⧸ term Q (k + 1)) := by
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (term Q (k + 1)) z
  apply ((commutatorElement_eq_one_iff_mul_comm).mp ?_).symm
  rw [← map_commutatorElement (QuotientGroup.mk' (term Q (k + 1)))]
  exact (QuotientGroup.eq_one_iff (N := term Q (k + 1)) _).mpr
    (commutator_mem_term_succ Q k hx y)

private theorem pow_mul_mod_term {Q : ℕ} (hQ : Odd Q) {j : ℕ} (hj : 1 ≤ j)
    {a b : G} (ha : a ∈ term Q j) (hb : b ∈ term Q j) :
    QuotientGroup.mk' (term Q (j + 3)) ((a * b) ^ Q) =
      QuotientGroup.mk' (term Q (j + 3)) (a ^ Q) *
        QuotientGroup.mk' (term Q (j + 3)) (b ^ Q) := by
  let π := QuotientGroup.mk' (term (G := G) Q (j + 3))
  have hmem : ⁅b, a⁆ ∈ term Q (j + 2) :=
    commutator_term_one_term_le Q j
      (Subgroup.commutator_mem_commutator (term_antitone Q hj hb) ha)
  have hz : ⁅π b, π a⁆ ∈ Subgroup.center (G ⧸ term Q (j + 3)) := by
    rw [← map_commutatorElement π]
    exact quotient_mk_center Q (j + 2) hmem
  have hpow : ⁅π b, π a⁆ ^ Q = 1 := by
    rw [← map_commutatorElement π, ← map_pow]
    exact (QuotientGroup.eq_one_iff (N := term Q (j + 3)) _).mpr
      (pow_mem_term_succ Q (j + 2) hmem)
  have hc (x : G ⧸ term Q (j + 3)) : Commute ⁅π b, π a⁆ x :=
    (Subgroup.mem_center_iff.mp hz x).symm
  change π ((a * b) ^ Q) = π (a ^ Q) * π (b ^ Q)
  simpa only [map_pow, map_mul] using odd_mul_pow_of_commuting_commutator hQ
    (hc (π a)) (hc (π b)) hpow

private def quotientInclusion (H N : Subgroup G) [N.Normal] :
    H ⧸ N.subgroupOf H →* G ⧸ N :=
  QuotientGroup.lift (N.subgroupOf H) ((QuotientGroup.mk' N).comp H.subtype)
    (fun x hx => (QuotientGroup.eq_one_iff (N := N) x.val).mpr hx)

private theorem quotientInclusion_injective (H N : Subgroup G) [N.Normal] :
    Function.Injective (quotientInclusion H N) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) z
  have hx : QuotientGroup.mk' N x.val = 1 := hz
  exact (QuotientGroup.eq_one_iff (N := N.subgroupOf H) x).mpr
    ((QuotientGroup.eq_one_iff (N := N) x.val).mp hx)

private def powerOnTerm {Q : ℕ} (hQ : Odd Q) {j : ℕ} (hj : 1 ≤ j) :
    term (G := G) Q j →* TwoLayers (G := G) Q (j + 1) where
  toFun x := QuotientGroup.mk' _ ⟨x.val ^ Q, pow_mem_term_succ Q j x.property⟩
  map_one' := by
    change QuotientGroup.mk' _ (⟨(1 : G) ^ Q, _⟩ : term (G := G) Q (j + 1)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    change (1 : G) ^ Q ∈ term Q (j + 3)
    rw [one_pow]
    exact one_mem _
  map_mul' x y := by
    let H := term (G := G) Q (j + 1)
    let N := term (G := G) Q (j + 3)
    let ι := quotientInclusion H N
    apply quotientInclusion_injective H N
    rw [map_mul ι]
    exact pow_mul_mod_term hQ hj x.property y.property

private theorem powerOnTerm_ker {Q : ℕ} (hQ : Odd Q) {j : ℕ} (hj : 1 ≤ j) :
    (term (G := G) Q (j + 2)).subgroupOf (term (G := G) Q j) ≤ (powerOnTerm hQ hj).ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  change QuotientGroup.mk' _ (⟨x.val ^ Q, _⟩ : term (G := G) Q (j + 1)) = 1
  exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_term_succ Q (j + 2) hx)

/-- Taking the `Q`th power from `C_{j+1}/C_{j+3}` to `C_{j+2}/C_{j+4}` in the
manuscript's notation, where `j ≥ 1` and `Q` is odd. -/
def twoLayerPower {Q : ℕ} (hQ : Odd Q) {j : ℕ} (hj : 1 ≤ j) :
    TwoLayers (G := G) Q j →* TwoLayers (G := G) Q (j + 1) :=
  QuotientGroup.lift _ (powerOnTerm hQ hj) (powerOnTerm_ker hQ hj)

/-- The two-layer power map evaluates to the `Q`th power on representatives. -/
theorem twoLayerPower_mk {Q : ℕ} (hQ : Odd Q) {j : ℕ} (hj : 1 ≤ j)
    (x : term (G := G) Q j) :
    twoLayerPower hQ hj (QuotientGroup.mk' _ x) =
      QuotientGroup.mk' _ (⟨x.val ^ Q, pow_mem_term_succ Q j x.property⟩ :
        term (G := G) Q (j + 1)) := by
  exact QuotientGroup.lift_mk' _ (φ := powerOnTerm hQ hj) (powerOnTerm_ker hQ hj) x

/-- The power map carries a conjugated representative to the conjugate of the powered one. -/
theorem twoLayerPower_conj_mk {Q : ℕ} (hQ : Odd Q) {j : ℕ} (hj : 1 ≤ j) (a : G)
    (x : term (G := G) Q j) :
    twoLayerPower hQ hj (QuotientGroup.mk' _ (MulAut.conjNormal a x)) =
      QuotientGroup.mk' _ (MulAut.conjNormal a
        (⟨x.val ^ Q, pow_mem_term_succ Q j x.property⟩ : term (G := G) Q (j + 1))) := by
  rw [twoLayerPower_mk]
  apply congrArg (QuotientGroup.mk' _)
  apply Subtype.ext
  exact (map_pow (MulAut.conj a) x.val Q).symm

/-- Modulo the fourth term, commuting with a `Q`th power in the second argument gives the
`Q`th power of the commutator. -/
theorem commutator_pow_right_mod_four {Q : ℕ} (hQ : Odd Q) (a b : G) :
    QuotientGroup.mk' (term Q 3) ⁅a, b ^ Q⁆ = QuotientGroup.mk' (term Q 3) ⁅a, b⁆ ^ Q := by
  let π := QuotientGroup.mk' (term (G := G) Q 3)
  let z := ⁅a, b⁆
  have ha : a ∈ term Q 0 := by
    rw [term_zero]
    exact Subgroup.mem_top a
  have hz : z ∈ term Q 1 := commutator_mem_term_succ Q 0 ha b
  have hc (x : G ⧸ term Q 3) : Commute ⁅π b, π z⁆ x := by
    have hmem : ⁅b, z⁆ ∈ term Q 2 := by
      rw [← commutatorElement_inv z b]
      exact inv_mem (commutator_mem_term_succ Q 1 hz b)
    rw [← map_commutatorElement π]
    exact (Subgroup.mem_center_iff.mp (quotient_mk_center Q 2 hmem) x).symm
  have hp : ⁅π b, π z⁆ ^ Q = 1 := by
    rw [← map_commutatorElement π, ← map_pow, ← commutatorElement_inv z b, inv_pow]
    exact (QuotientGroup.eq_one_iff (N := term Q 3) _).mpr
      (inv_mem (pow_mem_term_succ Q 2 (commutator_mem_term_succ Q 1 hz b)))
  change π ⁅a, b ^ Q⁆ = π z ^ Q
  apply mul_right_cancel (b := (π b) ^ Q)
  calc
    π ⁅a, b ^ Q⁆ * (π b) ^ Q = MulAut.conj (π a) ((π b) ^ Q) := by
      rw [← map_pow π, map_commutatorElement π, ← conj_eq_commutatorElement_mul]
    _ = (π z * π b) ^ Q := by
      rw [map_pow (MulAut.conj (π a)), conj_eq_commutatorElement_mul,
        ← map_commutatorElement π]
    _ = π z ^ Q * π b ^ Q := odd_mul_pow_of_commuting_commutator hQ (hc (π z)) (hc (π b)) hp

/-- Modulo the fourth term, commuting with a `Q`th power in the first argument gives the
`Q`th power of the commutator. -/
theorem commutator_pow_left_mod_four {Q : ℕ} (hQ : Odd Q) (a b : G) :
    QuotientGroup.mk' (term Q 3) ⁅a ^ Q, b⁆ = QuotientGroup.mk' (term Q 3) ⁅a, b⁆ ^ Q := by
  let π := QuotientGroup.mk' (term (G := G) Q 3)
  change π ⁅a ^ Q, b⁆ = π ⁅a, b⁆ ^ Q
  have h : (π ⁅b, a ^ Q⁆)⁻¹ = (π ⁅b, a⁆ ^ Q)⁻¹ :=
    congrArg Inv.inv (commutator_pow_right_mod_four hQ b a)
  rw [← inv_pow, ← map_inv π, ← map_inv π, commutatorElement_inv, commutatorElement_inv] at h
  exact h

end JannsenWingberg.LowerQCentral

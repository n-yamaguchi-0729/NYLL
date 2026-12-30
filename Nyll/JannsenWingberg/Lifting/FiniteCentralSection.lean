/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group

/-! # Factor sets from ordered lifts of finite central extension generators -/

public section

namespace JannsenWingberg

open scoped BigOperators commutatorElement IsMulCommutative

variable {E : Type*} [Group E]

private theorem commute_center (c : Subgroup.center E) (x : E) :
    x * c.val = c.val * x := Subgroup.mem_center_iff.mp c.property x

private theorem multiply_centered (c d : Subgroup.center E) (x y : E) :
    (c.val * x) * (d.val * y) = (c * d).val * (x * y) := by
  change (c.val * x) * (d.val * y) = (c.val * d.val) * (x * y)
  rw [← mul_assoc (c.val * x), mul_assoc c.val x, commute_center d x]
  group

private theorem powers_commutation (a b : E) (c : Subgroup.center E)
    (hc : c.val = ⁅a, b⁆) (m n : ℕ) :
    a ^ m * b ^ n = (c ^ (m * n)).val * (b ^ n * a ^ m) := by
  have ha : Commute a ⁅a, b⁆ := hc ▸ commute_center c a
  have hb : Commute b ⁅a ^ m, b⁆ := by
    rw [← ha.commutatorElement_pow_left m, ← hc]
    exact (show Commute b c.val from commute_center c b).pow_right m
  have hp : ⁅a ^ m, b ^ n⁆ = (c ^ (m * n)).val := by
    rw [← hb.commutatorElement_pow_right n, ← ha.commutatorElement_pow_left m, ← hc]
    change (c.val ^ m) ^ n = c.val ^ (m * n)
    rw [pow_mul]
  rw [← hp, commutatorElement_def]
  group

private def orderedPowers {n : ℕ} (y : Fin n → E) (a : Fin n → ℕ) : E :=
  (List.ofFn (fun i => y i ^ a i)).prod

private theorem orderedPowers_succ {n : ℕ} (y : Fin (n + 1) → E) (a : Fin (n + 1) → ℕ) :
    orderedPowers y a = y 0 ^ a 0 * orderedPowers (y ∘ Fin.succ) (a ∘ Fin.succ) := by
  simp only [orderedPowers, List.ofFn_succ, List.prod_cons, Function.comp_apply]

private theorem move_power {n : ℕ} (y : Fin n → E) (a : Fin n → ℕ) (x : E) (m : ℕ)
    (c : Fin n → Subgroup.center E) (hc : ∀ i, (c i).val = ⁅y i, x⁆) :
    orderedPowers y a * x ^ m =
      (∏ i, c i ^ (a i * m)).val * (x ^ m * orderedPowers y a) := by
  induction n with
  | zero =>
    simp only [orderedPowers, List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero,
      Subgroup.coe_one, one_mul, mul_one]
  | succ n ih =>
    let R := orderedPowers (y ∘ Fin.succ) (a ∘ Fin.succ)
    let d : Subgroup.center E := ∏ i : Fin n, c i.succ ^ (a i.succ * m)
    let d₀ := c 0 ^ (a 0 * m)
    have hTail : R * x ^ m = d.val * (x ^ m * R) :=
      ih (y ∘ Fin.succ) (a ∘ Fin.succ) (c ∘ Fin.succ) (fun i => hc i.succ)
    have hHead : y 0 ^ a 0 * x ^ m = d₀.val * (x ^ m * y 0 ^ a 0) :=
      powers_commutation (y 0) x (c 0) (hc 0) (a 0) m
    rw [orderedPowers_succ, Fin.prod_univ_succ]
    change (y 0 ^ a 0 * R) * x ^ m = (d₀ * d).val * (x ^ m * (y 0 ^ a 0 * R))
    calc
      _ = y 0 ^ a 0 * (R * x ^ m) := mul_assoc _ _ _
      _ = d.val * ((y 0 ^ a 0 * x ^ m) * R) := by
        rw [hTail, ← mul_assoc (y 0 ^ a 0) d.val, commute_center d]
        group
      _ = (d.val * d₀.val) * (x ^ m * (y 0 ^ a 0 * R)) := by rw [hHead]; group
      _ = _ := by rw [commute_center d₀ d.val]; rfl

private def commutatorCorrection {n : ℕ} (c : Fin n → Fin n → Subgroup.center E)
    (a b : Fin n → ℕ) : Subgroup.center E :=
  ∏ i, ∏ j, if i < j then c j i ^ (a j * b i) else 1

private theorem commutatorCorrection_succ {n : ℕ}
    (c : Fin (n + 1) → Fin (n + 1) → Subgroup.center E) (a b : Fin (n + 1) → ℕ) :
    commutatorCorrection c a b = (∏ j : Fin n, c j.succ 0 ^ (a j.succ * b 0)) *
      commutatorCorrection (fun j i => c j.succ i.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) := by
  unfold commutatorCorrection
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ, ite_eq_right (lt_irrefl _), one_mul]
    apply Finset.prod_congr rfl
    intro j _
    have hj : (0 : Fin (n + 1)) < j.succ := Nat.succ_pos j.val
    rw [ite_eq_left hj]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_succ, ite_eq_right (not_lt_of_ge (Fin.zero_le _)), one_mul]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.succ_lt_succ_iff, Function.comp_apply]

private theorem orderedPowers_mul {n : ℕ} (y : Fin n → E) (a b : Fin n → ℕ)
    (c : Fin n → Fin n → Subgroup.center E) (hc : ∀ j i, (c j i).val = ⁅y j, y i⁆) :
    orderedPowers y a * orderedPowers y b =
      (commutatorCorrection c a b).val * orderedPowers y (fun i => a i + b i) := by
  induction n with
  | zero =>
    simp only [orderedPowers, List.ofFn_zero, List.prod_nil, commutatorCorrection,
      Fin.prod_univ_zero, Subgroup.coe_one, one_mul]
  | succ n ih =>
    let A := orderedPowers (y ∘ Fin.succ) (a ∘ Fin.succ)
    let B := orderedPowers (y ∘ Fin.succ) (b ∘ Fin.succ)
    let R := orderedPowers (y ∘ Fin.succ) (fun i : Fin n => a i.succ + b i.succ)
    let d : Subgroup.center E := ∏ j : Fin n, c j.succ 0 ^ (a j.succ * b 0)
    let e := commutatorCorrection (fun j i : Fin n => c j.succ i.succ)
      (a ∘ Fin.succ) (b ∘ Fin.succ)
    have hMove : A * y 0 ^ b 0 = d.val * (y 0 ^ b 0 * A) :=
      move_power _ _ _ _ (fun j => c j.succ 0) (fun j => hc j.succ 0)
    have hTail : A * B = e.val * R :=
      ih (y ∘ Fin.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) _ (fun j i => hc j.succ i.succ)
    rw [orderedPowers_succ y a, orderedPowers_succ y b,
      orderedPowers_succ y (fun i => a i + b i), commutatorCorrection_succ]
    change (y 0 ^ a 0 * A) * (y 0 ^ b 0 * B) = (d * e).val * (y 0 ^ (a 0 + b 0) * R)
    calc
      _ = (y 0 ^ a 0 * (A * y 0 ^ b 0)) * B := by group
      _ = (d.val * (y 0 ^ a 0 * y 0 ^ b 0)) * (A * B) := by
        rw [hMove, ← mul_assoc (y 0 ^ a 0) d.val, commute_center d]
        group
      _ = _ := by rw [← pow_add, hTail]; exact multiply_centered d e _ R

private theorem orderedPowers_factor {n : ℕ} (y : Fin n → E) (a b : Fin n → ℕ)
    (c : Fin n → Subgroup.center E) (hc : ∀ i, y i ^ a i = (c i).val * y i ^ b i) :
    orderedPowers y a = (∏ i, c i).val * orderedPowers y b := by
  induction n with
  | zero =>
    simp only [orderedPowers, List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero,
      Subgroup.coe_one, one_mul]
  | succ n ih =>
    rw [orderedPowers_succ y a, orderedPowers_succ y b, Fin.prod_univ_succ, hc 0,
      ih (y ∘ Fin.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ) (fun i => hc i.succ)]
    exact multiply_centered (c 0) (∏ i : Fin n, c i.succ) _ _

/-- The ordered section associated to the standard representatives of the coordinates. -/
def finiteCentralSection {n Q : ℕ} (y : Fin n → E) (v : Fin n → ZMod Q) : E :=
  orderedPowers y (fun i => (v i).val)

/-- Multiplication of ordered lifts has the carry powers and the inverted ordered commutators
as its factor. The commutator coordinate for `i < j` is supplied as `⁅y j, y i⁆`. -/
theorem finiteCentralSection_mul {n Q : ℕ} [NeZero Q]
    (y : Fin n → E) (pow : Fin n → Subgroup.center E)
    (comm : Fin n → Fin n → Subgroup.center E)
    (hPow : ∀ i, (pow i).val = y i ^ Q) (hComm : ∀ j i, (comm j i).val = ⁅y j, y i⁆)
    (v w : Fin n → ZMod Q) :
    finiteCentralSection y v * finiteCentralSection y w =
      ((∏ i, ∏ j, if i < j then comm j i ^ ((v j).val * (w i).val) else 1) *
        ∏ i, pow i ^ (((v i).val + (w i).val) / Q)).val * finiteCentralSection y (v + w) := by
  let a (i : Fin n) := (v i).val
  let b (i : Fin n) := (w i).val
  let s (i : Fin n) := ((v + w) i).val
  let c (i : Fin n) := pow i ^ ((a i + b i) / Q)
  have hRed (i : Fin n) : y i ^ (a i + b i) = (c i).val * y i ^ s i := by
    have hi : a i + b i = Q * ((a i + b i) / Q) + s i := by
      change a i + b i = Q * ((a i + b i) / Q) + (v i + w i).val
      rw [ZMod.val_add]
      calc
        a i + b i = (a i + b i) % Q + Q * ((a i + b i) / Q) :=
          (Nat.mod_add_div (a i + b i) Q).symm
        _ = _ := Nat.add_comm _ _
    calc
      _ = y i ^ (Q * ((a i + b i) / Q) + s i) := congrArg (fun t => y i ^ t) hi
      _ = _ := by
        change y i ^ (Q * ((a i + b i) / Q) + s i) = (pow i).val ^ ((a i + b i) / Q) * y i ^ s i
        rw [hPow, pow_add, pow_mul]
  change orderedPowers y a * orderedPowers y b =
    (commutatorCorrection comm a b * ∏ i, c i).val * orderedPowers y s
  rw [orderedPowers_mul y a b comm hComm, orderedPowers_factor y _ s c hRed]
  exact (mul_assoc _ _ _).symm

/-- Ordered basis lifts give an actual section of the coordinate quotient. -/
theorem map_finiteCentralSection {n Q : ℕ} [NeZero Q]
    (q : E →* Multiplicative (Fin n → ZMod Q)) (y : Fin n → E)
    (hy : ∀ i, q (y i) = Multiplicative.ofAdd (Pi.single i 1)) (v : Fin n → ZMod Q) :
    q (finiteCentralSection y v) = Multiplicative.ofAdd v := by
  unfold finiteCentralSection orderedPowers
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod, toAdd_ofAdd]
  simp only [Function.comp_apply, map_pow, hy, toAdd_pow, toAdd_ofAdd]
  funext j
  rw [Finset.sum_apply]
  calc
    _ = ∑ i, (Pi.single i (v i) : Fin n → ZMod Q) j := by
      apply Finset.sum_congr rfl
      intro i _
      change (v i).val • ((Pi.single i (1 : ZMod Q) : Fin n → ZMod Q) j) =
        (Pi.single i (v i) : Fin n → ZMod Q) j
      by_cases hij : j = i
      · subst i
        rw [Pi.single_eq_same, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, nsmul_zero]
    _ = v j := Fintype.sum_pi_single j v

end JannsenWingberg

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Carry on finite unramified coordinates

The carry used in §6 of *Simplifying the Structure Theorem for Absolute Galois
Groups of p-adic Fields* is the quotient in Euclidean division of a translated
standard representative. The crossed identity and period follow from the
quotient–remainder formula.
-/

@[expose] public section

namespace JannsenWingberg

open scoped BigOperators

/-- Translate a standard residue by a natural number. -/
def cyclicShift {f : ℕ} (t : ℕ) (i : Fin f) : Fin f :=
  ⟨(i.val + t) % f, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Carry into the coefficient group when adding a natural number to a standard residue. -/
def cyclicCarry (Q : ℕ) {f : ℕ} (t : ℕ) (i : Fin f) : ZMod Q :=
  (((i.val + t) / f : ℕ) : ZMod Q)

/-- The carries of two successive translations add, using the translated index
for the second translation. -/
theorem cyclicCarry_add (Q : ℕ) {f : ℕ} (t u : ℕ) (i : Fin f) :
    cyclicCarry Q (t + u) i = cyclicCarry Q t i + cyclicCarry Q u (cyclicShift t i) := by
  have hf : 0 < f := Nat.zero_lt_of_lt i.isLt
  have hadd : i.val + (t + u) = ((i.val + t) % f + u) + f * ((i.val + t) / f) := by
    rw [Nat.add_right_comm, Nat.mod_add_div, Nat.add_assoc]
  unfold cyclicCarry cyclicShift
  rw [hadd, Nat.add_mul_div_left _ _ hf, Nat.cast_add, add_comm]

/-- Adding a multiple of the translation period `f * Q` gives the same carry in `ZMod Q`. -/
theorem cyclicCarry_add_period (Q : ℕ) {f : ℕ} (t k : ℕ) (i : Fin f) :
    cyclicCarry Q (t + f * Q * k) i = cyclicCarry Q t i := by
  unfold cyclicCarry
  rw [← Nat.add_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

/-- The carry uses only the residue of the translating integer modulo `f * Q`. -/
theorem cyclicCarry_mod_period (Q : ℕ) {f : ℕ} (t : ℕ) (i : Fin f) :
    cyclicCarry Q (t % (f * Q)) i = cyclicCarry Q t i := by
  calc
    _ = cyclicCarry Q (t % (f * Q) + f * Q * (t / (f * Q))) i :=
      (cyclicCarry_add_period Q (t % (f * Q)) (t / (f * Q)) i).symm
    _ = _ := by rw [Nat.mod_add_div]

/-- A translation by `f * k` carries precisely `k` at every index. -/
theorem cyclicCarry_mul (Q : ℕ) {f : ℕ} (k : ℕ) (i : Fin f) :
    cyclicCarry Q (f * k) i = (k : ZMod Q) := by
  unfold cyclicCarry
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt,
    Nat.zero_add]

/-- The unramified generator has exactly one nonzero carry coordinate before coefficient
reduction. -/
theorem sum_cyclicCarry_one (Q f : ℕ) (hf : 0 < f) :
    (∑ i : Fin f, cyclicCarry Q 1 i) = 1 := by
  let last : Fin f := ⟨f - 1, Nat.sub_lt hf Nat.one_pos⟩
  have hval (i : Fin f) : cyclicCarry Q 1 i = if i = last then 1 else 0 := by
    unfold cyclicCarry
    by_cases h : i = last
    · have hi : i.val + 1 = f := by
        rw [h]
        change f - 1 + 1 = f
        omega
      rw [ite_eq_left h, hi, Nat.div_self hf, Nat.cast_one]
    · have hi : i.val + 1 < f := by
        by_contra hnot
        apply h
        apply Fin.ext
        change i.val = f - 1
        have hlt := i.isLt
        omega
      rw [ite_eq_right h, Nat.div_eq_of_lt hi, Nat.cast_zero]
  simp only [hval, Fintype.sum_ite_eq']

private theorem cyclicShift_add {f : ℕ} (t u : ℕ) (i : Fin f) :
    cyclicShift (t + u) i = cyclicShift u (cyclicShift t i) := by
  apply Fin.ext
  change (i.val + (t + u)) % f = ((i.val + t) % f + u) % f
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem cyclicShift_mod_period (Q : ℕ) {f : ℕ} (t : ℕ) (i : Fin f) :
    cyclicShift (t % (f * Q)) i = cyclicShift t i := by
  apply Fin.ext
  change (i.val + t % (f * Q)) % f = (i.val + t) % f
  exact Nat.add_mod_eq_add_mod_left i.val (Nat.mod_mod_of_dvd t (dvd_mul_right f Q))

/-- The translation of the standard unramified residues by a class modulo `f * Q`. -/
def unramifiedShift (f Q : ℕ) (z : ZMod (f * Q)) (i : Fin f) : Fin f :=
  cyclicShift z.val i

/-- The zero unramified class fixes each standard residue. -/
theorem unramifiedShift_zero (f Q : ℕ) (i : Fin f) :
    unramifiedShift f Q 0 i = i := by
  apply Fin.ext
  change (i.val + (0 : ZMod (f * Q)).val) % f = i.val
  rw [ZMod.val_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

/-- Translations by finite unramified classes compose by addition. -/
theorem unramifiedShift_add (f Q : ℕ) [NeZero (f * Q)] (z u : ZMod (f * Q))
    (i : Fin f) :
    unramifiedShift f Q (z + u) i = unramifiedShift f Q u (unramifiedShift f Q z i) := by
  rw [unramifiedShift, ZMod.val_add, cyclicShift_mod_period, cyclicShift_add]
  rfl

/-- Translation of all coefficient functions is an additive equivalence. -/
def unramifiedTranslate (f Q : ℕ) [NeZero (f * Q)] (z : ZMod (f * Q)) :
    (Fin f → ZMod Q) ≃+ (Fin f → ZMod Q) where
  toFun x i := x (unramifiedShift f Q z i)
  invFun x i := x (unramifiedShift f Q (-z) i)
  left_inv x := by
    funext i
    change x (unramifiedShift f Q z (unramifiedShift f Q (-z) i)) = x i
    rw [← unramifiedShift_add, neg_add_cancel, unramifiedShift_zero]
  right_inv x := by
    funext i
    change x (unramifiedShift f Q (-z) (unramifiedShift f Q z i)) = x i
    rw [← unramifiedShift_add, add_neg_cancel, unramifiedShift_zero]
  map_add' _ _ := rfl

/-- Right translation on coefficient functions is the action in the carry semidirect product. -/
def cyclicCarryAction (f Q : ℕ) [NeZero (f * Q)] :
    Multiplicative (ZMod (f * Q)) →* MulAut (Multiplicative (Fin f → ZMod Q)) where
  toFun z := AddEquiv.toMultiplicative (unramifiedTranslate f Q z.toAdd)
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.ext
    funext i
    change x.toAdd (unramifiedShift f Q 0 i) = x.toAdd i
    rw [unramifiedShift_zero]
  map_mul' z u := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.ext
    funext i
    change x.toAdd (unramifiedShift f Q (z.toAdd + u.toAdd) i) =
      x.toAdd (unramifiedShift f Q u.toAdd (unramifiedShift f Q z.toAdd i))
    rw [unramifiedShift_add]

/-- The carry attached to an unramified class, reduced in the coefficient ring. -/
def unramifiedCarry (f Q : ℕ) (z : ZMod (f * Q)) (i : Fin f) : ZMod Q :=
  cyclicCarry Q z.val i

/-- The carry of the Frobenius class has total coefficient one. -/
theorem sum_unramifiedCarry_one (f Q : ℕ) (hf : 0 < f) :
    (∑ i : Fin f, unramifiedCarry f Q 1 i) = 1 := by
  simp only [unramifiedCarry, ZMod.val_one_eq_one_mod, cyclicCarry_mod_period]
  exact sum_cyclicCarry_one Q f hf

/-- The explicit carry section into the semidirect product with right translation. -/
def cyclicCarrySection (f Q : ℕ) [NeZero (f * Q)] :
    Multiplicative (ZMod (f * Q)) →*
      Multiplicative (Fin f → ZMod Q) ⋊[cyclicCarryAction f Q] Multiplicative (ZMod (f * Q)) where
  toFun z := ⟨Multiplicative.ofAdd (unramifiedCarry f Q z.toAdd), z⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Multiplicative.ext
      funext i
      change cyclicCarry Q (0 : ZMod (f * Q)).val i = 0
      simp only [ZMod.val_zero, cyclicCarry, Nat.add_zero, Nat.div_eq_of_lt i.isLt, Nat.cast_zero]
    · rfl
  map_mul' z u := by
    apply SemidirectProduct.ext
    · apply Multiplicative.ext
      funext i
      change cyclicCarry Q (z.toAdd + u.toAdd).val i =
        cyclicCarry Q z.toAdd.val i + cyclicCarry Q u.toAdd.val (cyclicShift z.toAdd.val i)
      rw [ZMod.val_add, cyclicCarry_mod_period, cyclicCarry_add]
    · rfl

/-- The right coordinate of the carry section is the original unramified class. -/
@[simp] theorem cyclicCarrySection_right (f Q : ℕ) [NeZero (f * Q)]
    (z : Multiplicative (ZMod (f * Q))) : (cyclicCarrySection f Q z).right = z := rfl

end JannsenWingberg

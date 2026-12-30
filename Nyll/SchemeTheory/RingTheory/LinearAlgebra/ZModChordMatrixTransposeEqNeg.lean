/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Skew symmetry of the oriented chord matrix

Walking from one endpoint to the other via a third point takes either
the direct distance or that distance plus one complete turn. The four
tests for a pair of chords can therefore be compared by adding lengths.
-/

@[expose] public section

namespace ZMod

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private def inside (x y z : ZMod N) : ℤ :=
  if z ≠ x ∧ (z - x).val < (y - x).val then 1 else 0

private theorem arc_length {x y z : ZMod N} (zx : z ≠ x) (zy : z ≠ y) :
    (N : ℤ) * inside x y z =
      N + ((y - x).val : ℤ) - (z - x).val - (y - z).val := by
  have path : z - x + (y - z) = y - x := by rw [add_comm, sub_add_sub_cancel]
  unfold inside
  rcases lt_or_ge ((z - x).val + (y - z).val) N with short | long
  · have eq := ZMod.val_add_of_lt short
    rw [path] at eq
    have nz := (ZMod.val_eq_zero (y - z)).not.mpr (sub_ne_zero.mpr zy.symm)
    have lt : (z - x).val < (y - x).val := by omega
    rw [ite_eq_left (And.intro zx lt), mul_one]
    omega
  · have eq := ZMod.val_add_val_of_le long
    rw [path] at eq
    have bound := ZMod.val_lt (y - z)
    have rev : ¬ (z - x).val < (y - x).val := by omega
    rw [ite_eq_right (fun h => rev h.2), mul_zero]
    omega

private theorem opposite_arcs {x y : ZMod N} (ne : x ≠ y) :
    (x - y).val + (y - x).val = N := by
  have e : y - x = -(x - y) := (neg_sub x y).symm
  rw [e, ZMod.neg_val, ite_eq_right (sub_ne_zero.mpr ne)]
  exact Nat.add_sub_of_le (ZMod.val_le _)

private theorem crossing_swap {x y z w : ZMod N}
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) :
    inside x y z - inside x y w = -(inside z w x - inside z w y) := by
  apply mul_left_cancel₀ (show (N : ℤ) ≠ 0 from Int.natCast_ne_zero.mpr (NeZero.ne N))
  rw [mul_neg, mul_sub, mul_sub, arc_length xz.symm yz.symm, arc_length xw.symm yw.symm,
    arc_length xz xw, arc_length yz yw]
  have h₁ := opposite_arcs xz
  have h₂ := opposite_arcs xw
  have h₃ := opposite_arcs yz
  have h₄ := opposite_arcs yw
  omega

theorem _root_.ZMod.chordMatrix_transpose_eq_neg {m : ℕ} [NeZero m]
    (a b : Fin m → ZMod (2 * m))
    (hdist : Function.Injective (fun p : Fin m × Bool => bif p.2 then a p.1 else b p.1)) :
    let P : Matrix (Fin m) (Fin m) ℤ := fun i j =>
      (if a j ≠ a i ∧ (a j - a i).val < (b i - a i).val then (1 : ℤ) else 0) -
      (if b j ≠ a i ∧ (b j - a i).val < (b i - a i).val then (1 : ℤ) else 0)
    P.transpose = -P := by
  intro P
  have nz : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  funext i j
  change inside (a j) (b j) (a i) - inside (a j) (b j) (b i) =
    -(inside (a i) (b i) (a j) - inside (a i) (b i) (b j))
  by_cases e : j = i
  · subst j
    simp only [inside, ne_eq, not_true_eq_false, false_and, lt_irrefl,
      and_false, ite_false, sub_self, neg_zero]
  · have disjoint (u v : Bool) :
        (bif u then a j else b j) ≠ (bif v then a i else b i) := by
      intro same
      have pairs : (j, u) = (i, v) := hdist same
      exact e (congrArg Prod.fst pairs)
    exact crossing_swap (disjoint true true) (disjoint true false)
      (disjoint false true) (disjoint false false)

end ZMod

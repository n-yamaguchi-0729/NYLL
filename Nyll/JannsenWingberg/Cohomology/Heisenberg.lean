/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Tactic.Ring

/-!
# The determinant extension for the model cup product

The formulas in §6 of *Simplifying the Structure Theorem for Absolute
Galois Groups of p-adic Fields* use the group law with central factor
`(ab' - ba')/2`. It is defined for an arbitrary scalar parameter, and
the commutator and coboundary comparisons use the inverse-of-two equation.
-/

@[expose] public section

namespace JannsenWingberg

/-- Two vector coordinates and a central coordinate for the determinant extension. -/
@[ext] structure Heisenberg {R : Type*} (half : R) where
  /-- The first vector coordinate. -/
  first : R
  /-- The second vector coordinate. -/
  second : R
  /-- The central coordinate in the standard section. -/
  central : R

namespace Heisenberg

variable {R : Type*} [CommRing R] {half : R}

instance : One (Heisenberg half) where one := ⟨0, 0, 0⟩

instance : Mul (Heisenberg half) where
  mul x y :=
    ⟨x.first + y.first, x.second + y.second,
      x.central + y.central + half * (x.first * y.second - x.second * y.first)⟩

instance : Inv (Heisenberg half) where inv x := ⟨-x.first, -x.second, -x.central⟩

/-- The first coordinate adds under multiplication. -/
@[simp] theorem first_mul (x y : Heisenberg half) :
    (x * y).first = x.first + y.first := rfl

/-- The second coordinate adds under multiplication. -/
@[simp] theorem second_mul (x y : Heisenberg half) :
    (x * y).second = x.second + y.second := rfl

/-- The central coordinate adds with the determinant correction. -/
@[simp] theorem central_mul (x y : Heisenberg half) :
    (x * y).central =
      x.central + y.central + half * (x.first * y.second - x.second * y.first) := rfl

/-- Inversion negates the first coordinate. -/
@[simp] theorem first_inv (x : Heisenberg half) : x⁻¹.first = -x.first := rfl

/-- Inversion negates the second coordinate. -/
@[simp] theorem second_inv (x : Heisenberg half) : x⁻¹.second = -x.second := rfl

/-- Inversion negates the central coordinate. -/
@[simp] theorem central_inv (x : Heisenberg half) : x⁻¹.central = -x.central := rfl

instance : Group (Heisenberg half) where
  mul_assoc x y z := by
    apply Heisenberg.ext
    · simp only [first_mul, add_assoc]
    · simp only [second_mul, add_assoc]
    · simp only [central_mul, first_mul, second_mul]
      ring
  one_mul x := by
    apply Heisenberg.ext
    · change 0 + x.first = x.first
      exact zero_add _
    · change 0 + x.second = x.second
      exact zero_add _
    · change 0 + x.central + half * (0 * x.second - 0 * x.first) = x.central
      ring
  mul_one x := by
    apply Heisenberg.ext
    · change x.first + 0 = x.first
      exact add_zero _
    · change x.second + 0 = x.second
      exact add_zero _
    · change x.central + 0 + half * (x.first * 0 - x.second * 0) = x.central
      ring
  inv_mul_cancel x := by
    apply Heisenberg.ext
    · change -x.first + x.first = 0
      exact neg_add_cancel _
    · change -x.second + x.second = 0
      exact neg_add_cancel _
    · change -x.central + x.central +
        half * (-x.first * x.second - -x.second * x.first) = 0
      ring

instance [Finite R] : Finite (Heisenberg half) :=
  Finite.of_injective (fun x => (x.first, x.second, x.central)) (by
    intro x y h
    exact Heisenberg.ext (congrArg Prod.fst h)
      (congrArg (fun p : R × R × R => p.2.1) h)
      (congrArg (fun p : R × R × R => p.2.2) h))

/-- The central inclusion. -/
def centralInclusion : Multiplicative R →* Heisenberg half where
  toFun z := ⟨0, 0, z.toAdd⟩
  map_one' := rfl
  map_mul' a b := by
    apply Heisenberg.ext
    · change 0 = 0 + 0
      exact (zero_add 0).symm
    · change 0 = 0 + 0
      exact (zero_add 0).symm
    · change a.toAdd + b.toAdd = a.toAdd + b.toAdd + half * (0 * 0 - 0 * 0)
      rw [zero_mul, sub_self, mul_zero, add_zero]

/-- The powers of an element multiply each of its three coordinates by the exponent. -/
theorem pow_eq (x : Heisenberg half) (n : ℕ) :
    x ^ n = ⟨(n : R) * x.first, (n : R) * x.second, (n : R) * x.central⟩ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply Heisenberg.ext
    · simp only [first_mul, Nat.cast_succ, add_mul, one_mul]
    · simp only [second_mul, Nat.cast_succ, add_mul, one_mul]
    · simp only [central_mul, Nat.cast_succ, add_mul, one_mul]
      ring

/-- The Heisenberg group is annihilated by every natural number annihilating the coefficients. -/
theorem pow_eq_one_of_natCast_eq_zero (x : Heisenberg half) {n : ℕ} (hn : (n : R) = 0) :
    x ^ n = 1 := by
  simp only [pow_eq, hn, zero_mul]
  rfl

/-- The commutator is central, with coordinate equal to the determinant. -/
theorem commutator_eq (hhalf : half + half = 1) (x y : Heisenberg half) :
    x * y * x⁻¹ * y⁻¹ =
      centralInclusion (Multiplicative.ofAdd (x.first * y.second - x.second * y.first)) := by
  apply Heisenberg.ext
  · change x.first + y.first + -x.first + -y.first = 0
    ring
  · change x.second + y.second + -x.second + -y.second = 0
    ring
  · unfold centralInclusion
    simp only [central_mul, first_mul, second_mul, central_inv, first_inv, second_inv]
    change _ = x.first * y.second - x.second * y.first
    calc
      _ = (half + half) * (x.first * y.second - x.second * y.first) := by ring
      _ = _ := by rw [hhalf, one_mul]

/-- On a pair of additive characters, the determinant factor set differs from the cup
factor set by the coboundary of the product cochain. -/
theorem determinant_sub_cup_eq_coboundary {G : Type*} [Group G]
    (hhalf : half + half = 1) (a b : G →* Multiplicative R) (x y : G) :
    half * ((a x).toAdd * (b y).toAdd - (b x).toAdd * (a y).toAdd) -
        (a x).toAdd * (b y).toAdd =
      half * ((a y).toAdd * (b y).toAdd) -
        half * ((a (x * y)).toAdd * (b (x * y)).toAdd) +
          half * ((a x).toAdd * (b x).toAdd) := by
  rw [a.map_mul, b.map_mul, toAdd_mul, toAdd_mul]
  calc
    _ = -((half + half) * ((a x).toAdd * (b y).toAdd)) +
        half * ((a x).toAdd * (b y).toAdd - (b x).toAdd * (a y).toAdd) := by
      rw [hhalf, one_mul]
      ring
    _ = _ := by ring

end Heisenberg

end JannsenWingberg

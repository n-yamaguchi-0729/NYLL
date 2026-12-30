/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Abel

/-! # Combining units on the two terminal sign corners -/

public section

namespace JannsenWingberg

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

omit [CommRing R] [Algebra R A] in
/-- Two units give a unit after projecting them onto complementary central corners. -/
theorem isUnit_centralIdempotent_split (e : A) (he : e * e = e)
    (hc : ∀ x : A, e * x = x * e) (u v : Aˣ) :
    IsUnit (e * (u : A) + (1 - e) * (v : A)) := by
  let c := 1 - e
  have hc₀ : ∀ x : A, c * x = x * c := by
    intro x
    change (1 - e) * x = x * (1 - e)
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have horth₁ : e * c = 0 := by
    change e * (1 - e) = 0
    rw [mul_sub, mul_one, he, sub_self]
  have horth₂ : c * e = 0 := by rw [hc₀, horth₁]
  have hcc : c * c = c := by
    change c * (1 - e) = c
    rw [mul_sub, mul_one, horth₂, sub_zero]
  have hsum : e + c = 1 := by
    change e + (1 - e) = 1
    abel
  have hmove (x y r t : A) (h : y * r = r * y) :
      (x * r) * (y * t) = (x * y) * (r * t) := by
    calc
      (x * r) * (y * t) = x * ((r * y) * t) := by simp only [mul_assoc]
      _ = (x * y) * (r * t) := by rw [← h, mul_assoc, mul_assoc]
  have hmul (a b a' b' : A) :
      (e * a + c * b) * (e * a' + c * b') = e * (a * a') + c * (b * b') := by
    rw [add_mul, mul_add, mul_add,
      hmove e e a a' (hc a), hmove e c a b' (hc₀ a),
      hmove c e b a' (hc b), hmove c c b b' (hc₀ b),
      he, horth₁, horth₂, hcc, zero_mul, zero_mul, add_zero, zero_add]
  refine ⟨⟨e * ↑u + c * ↑v, e * (↑u⁻¹ : A) + c * (↑v⁻¹ : A), ?_, ?_⟩, rfl⟩
  · rw [hmul, Units.mul_inv, Units.mul_inv, mul_one, mul_one, hsum]
  · rw [hmul, Units.inv_mul, Units.inv_mul, mul_one, mul_one, hsum]

/-- On the last corner of the odd-rank calculation, the two skew terms are
weighted by `1 - D` and `1 + D` for a central involution `D`. Their sum is a unit. -/
theorem isUnit_terminal_sign_split (D : A) (hD : D * D = 1)
    (hcomm : ∀ x : A, D * x = x * D) (half : R) (hh : half + half = 1)
    (u v : Aˣ) : IsUnit ((1 - D) * (u : A) + (1 + D) * (v : A)) := by
  let e := half • (1 - D)
  have he : e * e = e := by
    have h : (1 - D) * (1 - D) = (1 - D) + (1 - D) := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hD]
      abel
    change (half • (1 - D)) * (half • (1 - D)) = half • (1 - D)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, smul_add, ← add_smul, hh, one_smul]
  have hecomm (x : A) : e * x = x * e := by
    change (half • (1 - D)) * x = x * (half • (1 - D))
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub,
      one_mul, mul_one, hcomm]
  let two : Rˣ := Units.mkOfMulEqOne 2 half (by rw [two_mul, hh])
  let twoA := Units.map (algebraMap R A).toMonoidHom two
  have htwo : (twoA : A) = algebraMap R A 2 := rfl
  have hscale : (2 : R) • e = 1 - D := by
    change (2 : R) • (half • (1 - D)) = 1 - D
    rw [smul_smul, two_mul, hh, one_smul]
  have hscale' : (2 : R) • (1 - e) = 1 + D := by
    rw [smul_sub, hscale, ← one_add_one_eq_two, add_smul, one_smul]
    abel
  have hE (a : A) : e * ((twoA : A) * a) = (1 - D) * a := by
    rw [htwo, ← Algebra.smul_def, Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, hscale]
  have hC (a : A) : (1 - e) * ((twoA : A) * a) = (1 + D) * a := by
    rw [htwo, ← Algebra.smul_def, Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, hscale']
  have h := isUnit_centralIdempotent_split e he hecomm (twoA * u) (twoA * v)
  change IsUnit (e * ((twoA : A) * (u : A)) + (1 - e) * ((twoA : A) * (v : A))) at h
  rwa [hE, hC] at h

end JannsenWingberg

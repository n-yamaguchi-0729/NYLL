/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

/-! # Hochschild's formula by averaging over the prime field

For T(a) = d + a, multiplication intertwines T(a+b) with a sum of
commuting tensor operators. Thus T(a)^p(1) depends additively on a.
Average T(ca)^p(1)/c over nonzero prime-field scalars c. This kills
every coefficient except those from using multiplication once or p times.
-/

public section

namespace AlgebraicCurve.Hochschild

universe u v

open scoped TensorProduct
open Finset

variable {R : Type u} {F : Type v} [CommRing R] [CommRing F] [Algebra R F]

private theorem tensor_rule (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (d : Derivation R F F) (a b x y : F) :
    ((d.toLinearMap + LinearMap.mulLeft R (a + b)) ^ p) (x * y) =
      ((d.toLinearMap + LinearMap.mulLeft R a) ^ p) x * y +
        x * ((d.toLinearMap + LinearMap.mulLeft R b) ^ p) y := by
  let T (c : F) := d.toLinearMap + LinearMap.mulLeft R c
  let L := TensorProduct.map (T a) (1 : F →ₗ[R] F)
  let M := TensorProduct.map (1 : F →ₗ[R] F) (T b)
  let m := LinearMap.mul' R F
  have step : (T (a + b)).comp m = m.comp (L + M) := by
    apply TensorProduct.ext'
    intro u v
    simp only [L, M, m, T, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mul'_apply,
      TensorProduct.map_tmul, one_apply_eq_self, map_add]
    change d (u * v) + (a + b) * (u * v) = (d u + a * u) * v + u * (d v + b * v)
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have iterate (n : ℕ) (z : F ⊗[R] F) : (T (a + b) ^ n) (m z) = m (((L + M) ^ n) z) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change T (a + b) ((T (a + b) ^ n) (m z)) = _
      rw [ih]
      exact DFunLike.congr_fun step (((L + M) ^ n) z)
  have commute : Commute L M := by
    change L * M = M * L
    simp only [L, M, ← TensorProduct.map_mul, one_mul, mul_one]
  obtain ⟨r, eq⟩ := commute.exists_add_pow_prime_eq hp.out
  rw [mul_assoc (p : Module.End R (F ⊗[R] F)), mul_assoc (p : Module.End R (F ⊗[R] F)),
    ← nsmul_eq_mul] at eq
  have computation := iterate p (x ⊗ₜ[R] y)
  rw [eq, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_nsmul,
    nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul, add_zero] at computation
  simpa only [L, M, m, T, LinearMap.mul'_apply, LinearMap.add_apply, map_add,
    TensorProduct.map_pow, one_pow, TensorProduct.map_tmul, one_apply_eq_self] using computation

/-- Expand in a scalar killed by d, recording just the two endpoints. -/
private theorem endpoints (d : Derivation R F F) (a : F) (n : ℕ) :
    ∃ b : ℕ → F, b 0 = (d.toLinearMap ^ n) a ∧ b n = a ^ (n + 1) ∧
      b (n + 1) = 0 ∧ ∀ c : F, d c = 0 →
        ((d.toLinearMap + LinearMap.mulLeft R (c * a)) ^ (n + 1)) 1 =
          c * ∑ i ∈ range (n + 1), c ^ i * b i := by
  induction n with
  | zero =>
    refine ⟨fun i => if i = 0 then a else 0, ?_, (pow_one a).symm, rfl, ?_⟩
    · rw [pow_zero, one_apply_eq_self]
      rfl
    intro c _
    rw [pow_one, sum_range_one, pow_zero, one_mul]
    change d 1 + c * a * 1 = c * a
    rw [d.map_one_eq_zero, zero_add, mul_one]
  | succ n ih =>
    obtain ⟨b, first, last, past, expansion⟩ := ih
    let shift (k : ℕ) : F := Nat.casesOn (motive := fun _ => F) k 0 (fun i => a * b i)
    let coeff (i : ℕ) := if i ≤ n + 1 then d (b i) + shift i else 0
    refine ⟨coeff, ?_, ?_, ite_eq_right (Nat.not_succ_le_self _), ?_⟩
    · rw [show coeff 0 = d (b 0) + 0 from ite_eq_left (Nat.zero_le _), first, add_zero]
      exact congrArg (fun f : F →ₗ[R] F => f a) (pow_succ' d.toLinearMap n).symm
    · have h : coeff (n + 1) = d (b (n + 1)) + a * b n := ite_eq_left le_rfl
      rw [h, past, map_zero, zero_add, last, pow_succ' a (n + 1)]
    intro c hc
    have split : (∑ i ∈ range (n + 2), c ^ i * coeff i) =
        d (∑ i ∈ range (n + 1), c ^ i * b i) +
          c * a * ∑ i ∈ range (n + 1), c ^ i * b i := by
      have each (i : ℕ) (hi : i ∈ range (n + 2)) :
          c ^ i * coeff i = d (c ^ i * b i) + c ^ i * shift i := by
        have le := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [show coeff i = d (b i) + shift i from ite_eq_left le, mul_add, d.leibniz,
          d.leibniz_pow, hc, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul]
      rw [sum_congr rfl each, sum_add_distrib, sum_range_succ (fun i => d (c ^ i * b i)),
        past, mul_zero, map_zero, add_zero, map_sum,
        sum_range_succ' (fun i => c ^ i * shift i), show shift 0 = 0 from rfl,
        mul_zero, add_zero, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      change c ^ (i + 1) * (a * b i) = _
      rw [pow_succ]
      ring
    let T := d.toLinearMap + LinearMap.mulLeft R (c * a)
    rw [pow_succ' T]
    change d ((T ^ (n + 1)) 1) + c * a * ((T ^ (n + 1)) 1) = _
    rw [expansion c hc, d.leibniz, hc, smul_zero, add_zero, smul_eq_mul, split]
    ring

theorem _root_.Derivation.add_mulLeft_pow_char {R : Type u} {F : Type v} [CommRing R] [CommRing F]
    [Algebra R F] (p : ℕ) [Fact p.Prime] [CharP F p] (d : Derivation R F F) (a : F) :
    (d.toLinearMap + LinearMap.mulLeft R a) ^ p
      = d.toLinearMap ^ p + LinearMap.mulLeft R (a ^ p + (d.toLinearMap ^ (p - 1)) a) := by
  classical
  have hp := (Fact.out : p.Prime)
  let ι := ZMod.castHom (dvd_refl p) F
  let w (c : F) := ((d.toLinearMap + LinearMap.mulLeft R c) ^ p) 1
  have linear (c : ZMod p) : w (ι c * a) = ι c * w a := by
    have nat (k : ℕ) : w (k * a) = k * w a := by
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul, zero_mul]
        unfold w
        rw [LinearMap.mulLeft_zero_eq_zero, add_zero, ← Nat.sub_add_cancel hp.pos, pow_succ]
        change (d.toLinearMap ^ (p - 1)) (d 1) = 0
        rw [d.map_one_eq_zero, map_zero]
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        have sum : w (k * a + a) = w (k * a) + w a := by
          simpa only [w, one_mul, mul_one] using tensor_rule p d (k * a) a 1 1
        rw [sum, ih, add_mul, one_mul]
    rw [← ZMod.natCast_zmod_val c, map_natCast, nat]
  obtain ⟨b, first, last, _, eval⟩ := endpoints d a (p - 1)
  rw [Nat.sub_add_cancel hp.pos] at last eval
  have per (c : (ZMod p)ˣ) : (∑ i ∈ range p, ι (c : ZMod p) ^ i * b i) = w a := by
    have hc : d (ι (c : ZMod p)) = 0 := by
      rw [← ZMod.natCast_zmod_val (c : ZMod p), map_natCast, d.map_natCast]
    exact (Units.map ι.toMonoidHom c).isUnit.mul_left_cancel
      ((eval _ hc).symm.trans (linear c))
  have moment (i : ℕ) : (∑ c : (ZMod p)ˣ, ι (c : ZMod p) ^ i) =
      if p - 1 ∣ i then (-1 : F) else 0 := by
    simpa only [map_sum, map_pow, ZMod.card, apply_ite ι, map_neg, map_one, map_zero] using
      congrArg ι (FiniteField.sum_pow_units (ZMod p) i)
  have total : (∑ c : (ZMod p)ˣ, ∑ i ∈ range p, ι (c : ZMod p) ^ i * b i) =
      ∑ _c : (ZMod p)ˣ, w a := sum_congr rfl fun c _ => per c
  rw [sum_comm] at total
  have constant : (∑ _c : (ZMod p)ˣ, w a) = -w a := by
    have h := congrArg (fun r : F => r * w a) (moment 0)
    simpa only [pow_zero, sum_mul, one_mul, dvd_zero, ite_true, neg_one_mul] using h
  simp only [constant, ← sum_mul, moment] at total
  rw [show range p = range (p - 1 + 1) from congrArg range (Nat.sub_add_cancel hp.pos).symm,
    sum_range_succ, ite_eq_left (dvd_refl _), neg_one_mul,
    sum_eq_single_of_mem 0 (mem_range.mpr (Nat.sub_pos_of_lt hp.one_lt))] at total
  · rw [ite_eq_left (dvd_zero _), neg_one_mul, first, last, ← neg_add, neg_inj, add_comm] at total
    apply LinearMap.ext
    intro x
    have law := tensor_rule p d a 0 1 x
    rw [add_zero, one_mul, one_mul, LinearMap.mulLeft_zero_eq_zero, add_zero] at law
    change _ = w a * x + (d.toLinearMap ^ p) x at law
    rw [← total, add_comm (_ * x)] at law
    exact law
  · intro i hi ne
    rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) (mem_range.mp hi)), zero_mul]

end AlgebraicCurve.Hochschild

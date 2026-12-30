/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Ring

/-! # Combining approximate idempotents on two charts

Iterate the same cubic on both charts. Each step raises the precision
both of the idempotent equations and of their agreement. One torsion
calculation then removes the remaining error on the overlap.
-/

public section
universe u v
namespace TwoChartCech.Cover

variable {A : Type v} [CommRing A]

private def improve (x : A) : A := x + (1 - 2 * x) * (x * x - x)

private theorem improve_map {B : Type v} [CommRing B] {F : Type*}
    [FunLike F A B] [RingHomClass F A B] (f : F) (n : ℕ) (x : A) :
    f (improve^[n] x) = improve^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [improve, improve, map_add, map_mul, map_sub, map_one, map_mul, map_ofNat,
      map_sub, map_mul, ih]

private theorem improve_prec (I : Ideal A) {x : A} (hx : x * x - x ∈ I) (n : ℕ) :
    improve^[n] x - x ∈ I ∧
    improve^[n] x * improve^[n] x - improve^[n] x ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, sub_self, zero_add, pow_one] using
      And.intro I.zero_mem hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let y := improve^[n] x
    have h : y * y - y ∈ I := Ideal.pow_le_self (by omega : n + 1 ≠ 0) ih.2
    constructor
    · rw [improve, add_sub_right_comm]
      exact I.add_mem ih.1 (I.mul_mem_left _ h)
    · change improve y * improve y - improve y ∈ _
      rw [show improve y * improve y - improve y =
        ((3 - 2*y) * (-1 - 2*y)) * ((y*y-y) * (y*y-y)) by unfold improve; ring, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ih.2 h)

private theorem improve_match (I : Ideal A) {x y : A} (hy : y * y - y ∈ I)
    (e : x - y ∈ I) (n : ℕ) : improve^[n] x - improve^[n] y ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa only [Function.iterate_zero_apply, zero_add, pow_one] using e
  | succ n ih =>
    let a := improve^[n] x
    let b := improve^[n] y
    have h : b*b-b ∈ I := Ideal.pow_le_self (by omega : n + 1 ≠ 0) (improve_prec I hy n).2
    have d : a-b ∈ I := Ideal.pow_le_self (by omega : n + 1 ≠ 0) ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    change improve a - improve b ∈ _
    rw [show improve a - improve b =
        (a-b) * ((-6)*(b*b-b) + (3-2*a-4*b)*(a-b)) by unfold improve; ring]
    exact Ideal.mul_mem_mul ih (I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ d))

theorem exists_overlap_eq_sub_mem_span_of_H1_torsion_stable
    {R : Type u} [CommRing R] (𝒰 : TwoChartCech.Cover.{u, v} R) (p : R) (n : ℕ)
    (htors : ∀ x : 𝒰.structureSheaf.H1, p ^ (n + 1) • x = 0 → p ^ n • x = 0)
    (c0 : 𝒰.A0) (c1 : 𝒰.A1)
    (h0 : c0 * c0 - c0 ∈ Ideal.span {algebraMap R 𝒰.A0 p})
    (h1 : c1 * c1 - c1 ∈ Ideal.span {algebraMap R 𝒰.A1 p})
    (h01 : 𝒰.ρ0 c0 - 𝒰.ρ1 c1 ∈ Ideal.span {algebraMap R 𝒰.A01 p}) :
    ∃ (a0 : 𝒰.A0) (a1 : 𝒰.A1), 𝒰.ρ0 a0 = 𝒰.ρ1 a1 ∧
      a0 - c0 ∈ Ideal.span {algebraMap R 𝒰.A0 p} ∧ a1 - c1 ∈ Ideal.span {algebraMap R 𝒰.A1 p} := by
  let x := improve^[n] c0
  let y := improve^[n] c1
  have hy : 𝒰.ρ1 c1 * 𝒰.ρ1 c1 - 𝒰.ρ1 c1 ∈ Ideal.span {algebraMap R 𝒰.A01 p} := by
    rw [← map_mul, ← map_sub]
    have h := Ideal.mem_map_of_mem (I := Ideal.span {algebraMap R 𝒰.A1 p})
      (x := c1 * c1 - c1) 𝒰.ρ1.toRingHom h1
    have hc : 𝒰.ρ1.toRingHom (algebraMap R 𝒰.A1 p) = algebraMap R 𝒰.A01 p := 𝒰.ρ1.commutes p
    rw [Ideal.map_span, Set.image_singleton, hc] at h
    exact h
  let D := 𝒰.structureSheaf.cechDiff
  have diff (z : 𝒰.A0 × 𝒰.A1) : D z = 𝒰.ρ1 z.2 - 𝒰.ρ0 z.1 := by
    erw [Sections.cechDiff_apply]
    change (1 : 𝒰.A01) * 𝒰.ρ1 z.2 - 𝒰.ρ0 z.1 = _
    rw [one_mul]
  have deep : D (x, y) ∈ Ideal.span {algebraMap R 𝒰.A01 p ^ (n + 1)} := by
    rw [diff, ← Ideal.span_singleton_pow, ← neg_sub]
    apply Submodule.neg_mem
    change 𝒰.ρ0 (improve^[n] c0) - 𝒰.ρ1 (improve^[n] c1) ∈ _
    rw [improve_map, improve_map]
    exact improve_match _ hy h01 n
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp deep
  rw [← map_pow, ← Algebra.smul_def] at hz
  have tors : p ^ (n+1) • (Submodule.Quotient.mk z : 𝒰.structureSheaf.H1) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨(x,y), hz⟩
  have small := htors _ tors
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at small
  obtain ⟨w, hw⟩ := small
  have closed : D ((x,y) - p • w) = 0 := by
    rw [map_sub, map_smul, hz, show D w = p ^ n • z from hw, smul_smul, ← pow_succ', sub_self]
  rw [diff, sub_eq_zero] at closed
  have adjust {B : Type v} [CommRing B] [Algebra R B] {c : B}
      (hc : c*c-c ∈ Ideal.span {algebraMap R B p}) (d : B) :
      improve^[n] c - p • d - c ∈ Ideal.span {algebraMap R B p} := by
    rw [sub_right_comm, Algebra.smul_def]
    exact Ideal.sub_mem _ (improve_prec _ hc n).1 (Ideal.mem_span_singleton.mpr ⟨d, rfl⟩)
  exact ⟨x - p • w.1, y - p • w.2, closed.symm, adjust h0 w.1, adjust h1 w.2⟩

end TwoChartCech.Cover

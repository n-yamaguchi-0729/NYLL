/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Artinian.Module

/-! # Two squares in the fixed ring of a finite reduced algebra -/

public section

namespace JannsenWingberg

open Polynomial

private theorem exists_weighted_two_squares_field {K : Type*} [Field K] [Finite K]
    (A B : K) (hA : A ≠ 0) (hB : B ≠ 0) (hTwo : IsUnit (2 : K)) :
    ∃ x y : K, A * x ^ 2 + B * y ^ 2 = 1 := by
  let : Fintype K := Fintype.ofFinite K
  let f := C A * X ^ 2
  let g := C B * X ^ 2 - 1
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 hA
  have hg₀ : (C B * X ^ 2).degree = 2 := degree_C_mul_X_pow 2 hB
  have hg : g.degree = 2 := by
    change (C B * X ^ 2 - 1).degree = 2
    rw [degree_sub_eq_left_of_degree_lt, hg₀]
    rw [degree_one, hg₀]
    norm_num
  have hChar : ringChar K ≠ 2 := by
    intro h
    apply hTwo.ne_zero
    exact (CharP.cast_eq_zero_iff K (ringChar K) 2).mpr (by rw [h])
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (FiniteField.odd_card_of_char_ne_two hChar)
  change (C A * X ^ 2).eval x + (C B * X ^ 2 - 1).eval y = 0 at h
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one] at h
  rw [← add_sub_assoc] at h
  exact ⟨x, y, sub_eq_zero.mp h⟩

/-- Over a finite reduced commutative ring with two invertible, two fixed units
admit a two-squares solution in the fixed subring. The statement also applies
to the zero ring, whose product of residue fields is empty. -/
theorem exists_weighted_two_squares_fixed {C : Type*} [CommRing C] [Finite C] [IsReduced C]
    (S : C →+* C) (A B : C) (hA : IsUnit A) (hB : IsUnit B) (hTwo : IsUnit (2 : C))
    (hSA : S A = A) (hSB : S B = B) :
    ∃ x y : C, S x = x ∧ S y = y ∧ A * x ^ 2 + B * y ^ 2 = 1 := by
  let D := S.eqLocus (RingHom.id C)
  let a : D := ⟨A, hSA⟩
  let b : D := ⟨B, hSB⟩
  have ha : IsUnit a := (S.isUnit_eqLocus_mk_iff (RingHom.id C) hSA).mpr hA
  have hb : IsUnit b := (S.isUnit_eqLocus_mk_iff (RingHom.id C) hSB).mpr hB
  have ht : IsUnit (2 : D) := by
    have h : S (2 : C) = RingHom.id C 2 := by
      exact map_natCast S 2
    change IsUnit (⟨2, h⟩ : D)
    exact (S.isUnit_eqLocus_mk_iff (RingHom.id C) h).mpr hTwo
  let : IsReduced D := ⟨fun x hx => Subtype.ext (IsReduced.eq_zero _ (hx.map D.subtype))⟩
  let : IsArtinianRing D := isArtinian_of_finite
  let E := IsArtinianRing.equivPi D
  have hSolve (m : MaximalSpectrum D) :
      ∃ x y : D ⧸ m.asIdeal, E a m * x ^ 2 + E b m * y ^ 2 = 1 := by
    let K := D ⧸ m.asIdeal
    let : Field K := Ideal.Quotient.field m.asIdeal
    let q : D →+* K := Ideal.Quotient.mk m.asIdeal
    let : Finite K := Finite.of_surjective q Ideal.Quotient.mk_surjective
    have ht' : IsUnit (2 : K) := by
      have h := ht.map q
      rwa [map_ofNat] at h
    change ∃ x y : K, q a * x ^ 2 + q b * y ^ 2 = 1
    exact exists_weighted_two_squares_field (q a) (q b) (ha.map q).ne_zero
      (hb.map q).ne_zero ht'
  choose x y hxy using hSolve
  let u := E.symm x
  let v := E.symm y
  have hUV : a * u ^ 2 + b * v ^ 2 = 1 := by
    apply E.injective
    simp only [map_add, map_mul, map_pow, map_one, u, v, AlgEquiv.apply_symm_apply]
    funext m
    exact hxy m
  exact ⟨u, v, u.property, v.property, congrArg Subtype.val hUV⟩

end JannsenWingberg

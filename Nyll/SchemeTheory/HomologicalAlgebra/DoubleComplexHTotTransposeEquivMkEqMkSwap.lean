/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex

import Nyll.SchemeTheory.HomologicalAlgebra.DoubleComplexHTotEquiv

/-! # The Koszul sign under transposition

On each diagonal apply the signed permutation twice to recover the identity.
The two exponent rules work in arbitrary additive groups.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs
namespace DoubleComplex_exists_HTot_transpose_equiv_mk_eq_mk_swap

universe u

namespace P0SOL

open DoubleComplex

variable {R : Type u} [CommRing R]

private theorem cancelSigns (a : ℕ) : (-1 : ℤ) ^ a * (-1) ^ a = 1 := by
  rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

private theorem shiftHorizontal {A : Type*} [AddCommGroup A] (p q : ℕ) (x : A) :
    (-1 : ℤ) ^ (p * q) • x =
      (-1 : ℤ) ^ ((p + 1) * q) • ((-1 : ℤ) ^ q • x) := by
  rw [Nat.succ_mul, pow_add, smul_smul, mul_assoc, cancelSigns, mul_one]

private theorem shiftVertical {A : Type*} [AddCommGroup A] (p q : ℕ) (x : A) :
    (-1 : ℤ) ^ p • ((-1 : ℤ) ^ (p * q) • x) = (-1 : ℤ) ^ (p * (q + 1)) • x := by
  rw [smul_smul, mul_comm, ← pow_add, Nat.mul_succ]

theorem key_succ_succ (D : DoubleComplex.Bounded R) (p' q' : ℕ) (x₁ : D.C p' (q' + 1)) (x₂ : D.C
  (p' + 1) q') :
    D.dH p' (q' + 1) (((-1 : ℤ) ^ (p' * (q' + 1))) • x₁) +
        ((-1 : ℤ) ^ (p' + 1)) • D.dV (p' + 1) q' (((-1 : ℤ) ^ ((p' + 1) * q')) • x₂) =
      ((-1 : ℤ) ^ ((p' + 1) * (q' + 1))) •
        (D.dV (p' + 1) q' x₂ + ((-1 : ℤ) ^ (q' + 1)) • D.dH p' (q' + 1) x₁) := by
  rw [map_zsmul, map_zsmul, shiftHorizontal p' (q' + 1), shiftVertical (p' + 1) q',
    ← smul_add]
  exact congrArg (_ • ·) (add_comm _ _)

private def flipSigned (D : Bounded R) (n : ℕ) : Tot (transpose D) n →ₗ[R] Tot D n :=
  LinearMap.pi fun i : Diag n =>
    (-1 : ℤ) ^ (i.val.1 * i.val.2) •
      LinearMap.proj (R := R) (φ := fun j : Diag n => D.C j.val.2 j.val.1)
        ⟨(i.val.2, i.val.1), (Nat.add_comm _ _).trans i.property⟩

private theorem twice (D : Bounded R) (n : ℕ) :
    flipSigned D n ∘ₗ flipSigned (transpose D) n = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun ⟨⟨a, b⟩, h⟩ => ?_
  change (-1 : ℤ) ^ (a * b) • ((-1 : ℤ) ^ (b * a) • (x ⟨(a, b), h⟩ : D.C a b)) =
    x ⟨(a, b), h⟩
  rw [Nat.mul_comm b a, smul_smul, cancelSigns, one_smul]

private theorem cochain (D : Bounded R) (n : ℕ) (x : Tot (transpose D) n) :
    dTot D n (flipSigned D n x) = flipSigned D (n + 1) (dTot (transpose D) n x) := by
  funext i
  obtain ⟨⟨p, q⟩, h⟩ := i
  change dTotH D ⟨(p, q), h⟩ (flipSigned D n x) +
      (-1 : ℤ) ^ p • dTotV D ⟨(p, q), h⟩ (flipSigned D n x) =
    (-1 : ℤ) ^ (p * q) • (dTotH (transpose D) ⟨(q, p), (Nat.add_comm _ _).trans h⟩ x +
      (-1 : ℤ) ^ q • dTotV (transpose D) ⟨(q, p), (Nat.add_comm _ _).trans h⟩ x)
  rw [smul_add]
  refine (add_comm _ _).trans ?_
  congr 1
  · cases q with
    | zero => simp only [dTotH, dTotV, LinearMap.zero_apply, smul_zero]; rfl
    | succ b =>
      change (-1 : ℤ) ^ p • D.dV p b
        ((-1 : ℤ) ^ (p * b) • (x ⟨(b, p), by omega⟩ : D.C p b)) =
          (-1 : ℤ) ^ (p * (b + 1)) • D.dV p b (x ⟨(b, p), by omega⟩)
      erw [map_zsmul, shiftVertical]
  · cases p with
    | zero => simp only [dTotH, dTotV, LinearMap.zero_apply, smul_zero]; rfl
    | succ a =>
      change D.dH a q ((-1 : ℤ) ^ (a * q) • (x ⟨(q, a), by omega⟩ : D.C a q)) =
        (-1 : ℤ) ^ ((a + 1) * q) • ((-1 : ℤ) ^ q • D.dH a q (x ⟨(q, a), by omega⟩))
      erw [map_zsmul, shiftHorizontal a q]

end P0SOL

open DoubleComplex P0SOL

theorem _root_.DoubleComplex.exists_HTot_transpose_equiv_mk_eq_mk_swap
    {R : Type u} [CommRing R] (D : DoubleComplex.Bounded R) (n : ℕ) :
    ∃ e : DoubleComplex.HTot (DoubleComplex.transpose D) n ≃ₗ[R] DoubleComplex.HTot D n,
      ∀ (z : DoubleComplex.Tot (DoubleComplex.transpose D) n)
        (hz : z ∈ LinearMap.ker (DoubleComplex.dTot (DoubleComplex.transpose D) n)),
        ∃ hSz : (fun pq : DoubleComplex.Diag n =>
            ((-1 : ℤ) ^ (pq.val.1 * pq.val.2)) • (show D.C pq.val.1 pq.val.2 from z ⟨(pq.val.2,
              pq.val.1),
              by have := pq.property; omega⟩))
              ∈ LinearMap.ker (DoubleComplex.dTot D n),
          e (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨_, hSz⟩ := by
  let T (k : ℕ) : Tot (transpose D) k ≃ₗ[R] Tot D k :=
    LinearEquiv.ofLinearMap (flipSigned D k) (flipSigned (transpose D) k)
      (twice D k) (twice (transpose D) k)
  obtain ⟨E, hE⟩ := exists_HTot_equiv_of_total_equiv (D := transpose D) (D' := D)
    T (cochain D) n
  exact ⟨E, fun z hz => hE ⟨z, hz⟩⟩

end DoubleComplex_exists_HTot_transpose_equiv_mk_eq_mk_swap
end AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs

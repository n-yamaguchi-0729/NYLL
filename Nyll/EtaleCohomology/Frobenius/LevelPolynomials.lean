/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.LevelDetection
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Localization.Integral

/-!
# Frobenius eigenvalues from separate finite identifications

A characteristic polynomial on one rational inverse limit annihilates
the other. Clear its denominators before testing at finite level. No
comparison of the reduction morphisms of the two systems is needed.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace EtaleCohomology

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]

private theorem intertwine_aeval (f : V →ₗ[R] W)
    (S : Module.End R V) (T : Module.End R W) (h : ∀ x, f (S x) = T (f x))
    (p : R[X]) (v : V) : f (aeval S p v) = aeval T p (f v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp only [aeval_C, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval S), map_mul (aeval T), aeval_X, aeval_X,
      mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

private theorem baseChange_aeval (K : Type*) [CommRing K] [Algebra R K]
    (S : Module.End R V) (p : R[X]) :
    (aeval S p).baseChange K = aeval (S.baseChange K) (p.map (algebraMap R K)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul, LinearMap.baseChange_one,
      IsScalarTower.algebraMap_smul]
  | add p q hp hq => rw [map_add, LinearMap.baseChange_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval S), LinearMap.baseChange_mul, aeval_X,
      Polynomial.map_mul, Polynomial.map_X, map_mul (aeval (S.baseChange K)), aeval_X, ih]

variable {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)] [∀ n, Finite (B n)]
    (K : Type*) [Field K] [Algebra R K] [IsLocalization R⁰ K]
    [IsNoetherian R V] [IsNoetherian R W]

open EtaleCohomology.Classical
open scoped TensorProduct

/-- Independent equivariant embeddings at every level suffice to transfer
annihilating polynomials to the rational inverse limit on the source. -/
theorem aeval_eq_zero_of_level_embeddings
    (π : ∀ n, V →ₗ[R] A n) (σ : ∀ n, W →ₗ[R] B n) (t : ∀ n, B (n + 1) →ₗ[R] B n)
    (p : R⁰) (hπ : ∀ n x, π n x = 0 ↔ ∃ y, p.val ^ (n + 1) • y = x)
    (hs : ∀ x, (∀ n, π n x = 0) → x = 0)
    (hσ : ∀ y : sequentialLimit B (fun n => (t n).toAddMonoidHom), ∃ w, ∀ n, σ n w = y.val n)
    (ht : ∀ n x, t n x = 0 → p.val • x = 0)
    (S : Module.End R V) (T : Module.End R W) (D : ∀ n, Module.End R (B n))
    (hd : ∀ n x, t n (D (n + 1) x) = D n (t n x))
    (hT : ∀ n x, σ n (T x) = D n (σ n x))
    (e : ∀ n, A n →ₗ[R] B n) (he : ∀ n, Function.Injective (e n))
    (hS : ∀ n x, e n (π n (S x)) = D n (e n (π n x)))
    (P : K[X]) (h : aeval (T.baseChange K) P = 0) : aeval (S.baseChange K) P = 0 := by
  let Q := IsLocalization.integerNormalization R⁰ P
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec R⁰ P
  have hm : Q.map (algebraMap R K) = algebraMap R K b • P :=
    hQ.trans (IsScalarTower.algebraMap_smul K b P).symm
  have hz : (aeval T Q).baseChange K = 0 := by
    rw [baseChange_aeval, hm, map_smul, h, smul_zero]
  have h' := baseChange_eq_zero_of_level_embeddings K π σ t p hπ hs hσ ht
    (aeval S Q) (aeval T Q) (fun n => aeval (D n) Q)
    (fun n => intertwine_aeval (t n) _ _ (hd n) Q)
    (fun n => intertwine_aeval (σ n) _ _ (hT n) Q) e he
    (fun n => intertwine_aeval ((e n).comp (π n)) _ _ (hS n) Q) hz
  rw [baseChange_aeval, hm, map_smul] at h'
  apply (IsLocalization.map_units K (⟨b, hb⟩ : R⁰)).smul_left_cancel.mp
  rw [smul_zero]
  exact h'

/-- Every root of the characteristic polynomial, after an arbitrary field
embedding, is a root of every annihilating polynomial. -/
theorem isRoot_map_of_aeval_zero {k L : Type*} [Field k] [Field L] (ι : k →+* L)
    {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (S : Module.End k M) (P : k[X]) (h : aeval S P = 0)
    {z : L} (hz : (S.charpoly.map ι).IsRoot z) : (P.map ι).IsRoot z := by
  let := ι.toAlgebra
  have he : (S.baseChange L).charpoly.IsRoot z := by
    rw [LinearMap.charpoly_baseChange]
    exact hz
  have hr := Module.End.isRoot_of_hasEigenvalue
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr he)
  have ha : aeval (S.baseChange L) (P.map ι) = 0 := by
    exact (baseChange_aeval L S P).symm.trans
      ((congrArg (fun f : Module.End k M => f.baseChange L) h).trans LinearMap.baseChange_zero)
  obtain ⟨Q, hQ⟩ := minpoly.dvd L (S.baseChange L) ha
  rw [hQ, Polynomial.IsRoot, eval_mul, hr.eq_zero, zero_mul]

end EtaleCohomology

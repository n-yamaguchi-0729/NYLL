/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Polynomial.Reverse
import StacksFrontier.RingTheory.Polynomial.ResultantWeightedDegree

/-!
# The leading term of a split trace discriminant

Pair two multiplication matrices before taking their trace. Each diagonal term
uses the same intermediate weights in opposite directions. Simultaneous
diagonalization identifies the top matrix, and the Stacks weighted determinant
bound makes its determinant the leading coefficient.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs.Discr_ne_zero_of_normalForm_split

open Polynomial Matrix

universe u v

noncomputable section

namespace DiscSplitSol

theorem coeff_prod_of_natDegree_le {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (N : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ N i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, N i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, N i) = ∏ i ∈ s, (f i).coeff (N i) := by
  classical
  have bound (t : Finset ι) (ht : ∀ i ∈ t, (f i).natDegree ≤ N i) :
      (∏ i ∈ t, f i).natDegree ≤ ∑ i ∈ t, N i :=
    (Polynomial.natDegree_prod_le t f).trans (Finset.sum_le_sum ht)
  refine ⟨bound s h, ?_⟩
  have backwards : reflect (∑ i ∈ s, N i) (∏ i ∈ s, f i) = ∏ i ∈ s, reflect (N i) (f i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty, reflect_one, pow_zero]
    | insert i t hi ih =>
      have ht : ∀ j ∈ t, (f j).natDegree ≤ N j := fun j hj => h j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
        reflect_mul _ _ (h i (Finset.mem_insert_self i t)) (bound t ht), ih ht]
  have constant := congrArg (fun p : R[X] => p.coeff 0) backwards
  simpa only [Polynomial.coeff_zero_prod, coeff_reflect, revAt_zero] using constant

/-- Extract the top coefficient for a matrix with a weight assigned to each row and column. -/
private theorem weighted_det {ι : Type*} {R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R[X]) (B : Matrix ι ι R) (w : ι → ℕ)
    (entry : ∀ i j, (A i j).natDegree ≤ w i + w j ∧ (A i j).coeff (w i + w j) = B i j) :
    A.det.coeff ((∑ i, w i) + ∑ i, w i) = B.det := by
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have product := (DiscSplitSol.coeff_prod_of_natDegree_le Finset.univ
    (fun i => A (σ i) i) (fun i => w (σ i) + w i) (fun i _ => (entry (σ i) i).1)).2
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ w] at product
  simp only [Units.smul_def, zsmul_eq_mul]
  rw [← C_eq_intCast, coeff_C_mul, product]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (entry (σ i) i).2

/-- In a trace of a product the two intermediate weights cancel. -/
private theorem paired_entry {R : Type*} [CommRing R] (p q : R[X]) (a b u v : ℕ)
    (hp : p ≠ 0 → p.natDegree + u ≤ a + v)
    (hq : q ≠ 0 → q.natDegree + v ≤ b + u) :
    (p * q).natDegree ≤ a + b ∧
      (p * q).coeff (a + b) = p.coeff (a + v - u) * q.coeff (b + u - v) := by
  by_cases zp : p = 0
  · constructor
    · rw [zp, zero_mul, natDegree_zero]
      exact Nat.zero_le _
    · rw [zp, zero_mul, coeff_zero, coeff_zero, zero_mul]
  by_cases zq : q = 0
  · constructor
    · rw [zq, mul_zero, natDegree_zero]
      exact Nat.zero_le _
    · rw [zq, mul_zero, coeff_zero, coeff_zero, mul_zero]
  have dp := hp zp
  have dq := hq zq
  refine ⟨natDegree_mul_le.trans (by omega), ?_⟩
  rw [show a + b = (a + v - u) + (b + u - v) by omega]
  exact coeff_mul_add_eq_of_natDegree_le (by omega) (by omega)

/-- Read a trace pairing after simultaneous diagonalization. -/
private theorem diagonal_pairing {ι : Type*} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (T P Q : Matrix ι ι K) (hT : IsUnit T.det) (x y : ι → K)
    (hP : T * P = Matrix.diagonal x * T) (hQ : T * Q = Matrix.diagonal y * T) :
    Matrix.trace (P * Q) = ∑ i, x i * y i := by
  calc
    Matrix.trace (P * Q) = Matrix.trace (T * (P * Q) * T⁻¹) := by
      rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul T hT, Matrix.one_mul]
    _ = ∑ i, x i * y i := by
      rw [← Matrix.mul_assoc T P Q, hP, Matrix.mul_assoc _ T Q, hQ,
        ← Matrix.mul_assoc (Matrix.diagonal x) (Matrix.diagonal y) T,
        Matrix.mul_assoc _ T T⁻¹, Matrix.mul_nonsing_inv T hT, Matrix.mul_one,
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

section Main

variable {K : Type u} [Field K] {n : ℕ} {B : Type v} [CommRing B] [Algebra K[X] B]

/-- The split matrix determines both the degree and the leading coefficient. -/
theorem discr_leading_term (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
    (hb0 : b 0 = 1) (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → ((b.repr (b i * b j)) k).natDegree ≤ d i + d j - d k)
    (τ : Fin (n + 1) → Fin (n + 1) → K) (hτu : IsUnit (Matrix.det (Matrix.of τ)))
    (hτ0 : ∀ j, τ j 0 = 1)
    (hτm : ∀ j i i', i ≠ 0 → i' ≠ 0 →
      τ j i * τ j i' = ∑ k, ((b.repr (b i * b i')) k).coeff (d i + d i' - d k) * τ j k) :
    (Algebra.discr K[X] b).natDegree = (∑ i, d i) + (∑ i, d i) ∧
    (Algebra.discr K[X] b).leadingCoeff = (Matrix.of τ).det * (Matrix.of τ).det := by
  classical
  let M := fun i : Fin (n + 1) => Algebra.leftMulMatrix b (b i)
  let L := fun i : Fin (n + 1) => Matrix.of fun k j => (M i k j).coeff (d i + d j - d k)
  let T := Matrix.of τ
  have weight (i j k : Fin (n + 1)) (ne : M i k j ≠ 0) :
      (M i k j).natDegree + d k ≤ d i + d j := by
    change Algebra.leftMulMatrix b (b i) k j ≠ 0 at ne
    change (Algebra.leftMulMatrix b (b i) k j).natDegree + d k ≤ d i + d j
    rw [Algebra.leftMulMatrix_eq_repr_mul] at ne ⊢
    by_cases hi : i = 0
    · subst i
      rw [hb0, one_mul, b.repr_self, Finsupp.single_apply] at ne ⊢
      by_cases e : j = k
      · rw [ite_eq_left e.symm, natDegree_one, hd0, e]
      · exact (ne (ite_eq_right (Ne.symm e))).elim
    by_cases hj : j = 0
    · subst j
      rw [hb0, mul_one, b.repr_self, Finsupp.single_apply] at ne ⊢
      by_cases e : i = k
      · rw [ite_eq_left e.symm, natDegree_one, hd0, e, zero_add, add_zero]
      · exact (ne (ite_eq_right (Ne.symm e))).elim
    have hk : d k ≤ 2 := by
      by_cases eq : k = 0
      · rw [eq, hd0]
        exact Nat.zero_le _
      · rcases hd k eq with h | h <;> omega
    have a := hd i hi
    have c := hd j hj
    have deg := hdeg i j k hi hj
    omega
  have unitColumn (i k : Fin (n + 1)) :
      ((b.repr (b i)) k).coeff (d i - d k) = if i = k then 1 else 0 := by
    rw [b.repr_self, Finsupp.single_apply]
    by_cases eq : i = k
    · rw [ite_eq_left eq.symm, ite_eq_left eq, eq, Nat.sub_self, AddMonoidAlgebra.coeff_one_zero]
    · rw [ite_eq_right (Ne.symm eq), ite_eq_right eq, coeff_zero]
  have eigen (i : Fin (n + 1)) : T * L i = Matrix.diagonal (fun j => τ j i) * T := by
    ext j m
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    change ∑ k, τ j k * (Algebra.leftMulMatrix b (b i) k m).coeff (d i + d m - d k) =
      τ j i * τ j m
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hi : i = 0
    · subst i
      simp only [hb0, one_mul, hd0, zero_add, unitColumn, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, hτ0]
    by_cases hm : m = 0
    · subst m
      simp only [hb0, mul_one, hd0, add_zero, unitColumn, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, hτ0]
    rw [hτm j i m hi hm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have entry (i j : Fin (n + 1)) :
      (Algebra.traceMatrix K[X] b i j).natDegree ≤ d i + d j ∧
      (Algebra.traceMatrix K[X] b i j).coeff (d i + d j) = (Tᵀ * T) i j := by
    have pair (k m : Fin (n + 1)) :
        (M i k m * M j m k).natDegree ≤ d i + d j ∧
        (M i k m * M j m k).coeff (d i + d j) = L i k m * L j m k :=
      paired_entry (M i k m) (M j m k) (d i) (d j) (d k) (d m)
        (weight i m k) (weight j k m)
    have projected : (Tᵀ * T) i j = Matrix.trace (L i * L j) := by
      rw [Matrix.mul_apply]
      exact (diagonal_pairing T (L i) (L j) hτu (fun r => τ r i) (fun r => τ r j)
        (eigen i) (eigen j)).symm
    rw [projected, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Algebra.trace_eq_matrix_trace b, map_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, finsetSum_coeff]
    constructor
    · exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
        natDegree_sum_le_of_forall_le _ _ fun m _ => (pair k m).1
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => (pair k m).2
  have top := weighted_det (Algebra.traceMatrix K[X] b) (Tᵀ * T) d entry
  rw [Matrix.det_mul, Matrix.det_transpose] at top
  have upper : (Algebra.traceMatrix K[X] b).det.natDegree ≤ (∑ i, d i) + ∑ i, d i := by
    have bound := Polynomial.natDegree_det_le_of_natDegree_le_add (Algebra.traceMatrix K[X] b)
      (fun i => (d i : ℤ)) (fun i => (d i : ℤ)) (fun i j _ => by exact_mod_cast (entry i j).1)
    simpa only [← Nat.cast_sum, ← Nat.cast_add, Int.toNat_natCast] using bound
  have degree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero upper
    (fun h => mul_ne_zero hτu.ne_zero hτu.ne_zero (top.symm.trans h))
  rw [Algebra.discr_def, Polynomial.leadingCoeff, degree]
  exact ⟨rfl, top⟩

theorem main (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
    (hb0 : b 0 = 1) (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → ((b.repr (b i * b j)) k).natDegree ≤ d i + d j - d k)
    (τ : Fin (n + 1) → Fin (n + 1) → K) (hτu : IsUnit (Matrix.det (Matrix.of τ)))
    (hτ0 : ∀ j, τ j 0 = 1)
    (hτm : ∀ j i i', i ≠ 0 → i' ≠ 0 →
      τ j i * τ j i' = ∑ k, ((b.repr (b i * b i')) k).coeff (d i + d i' - d k) * τ j k) :
    Algebra.discr K[X] b ≠ 0 := by
  have leading := (discr_leading_term b d hb0 hd0 hd hdeg τ hτu hτ0 hτm).2
  apply Polynomial.leadingCoeff_ne_zero.mp
  rw [leading]
  exact mul_ne_zero hτu.ne_zero hτu.ne_zero

end Main

end DiscSplitSol

end

theorem _root_.AlgebraicCurve.discr_ne_zero_of_normalForm_split
    (K : Type u) [Field K] (n : ℕ) (B : Type v) [CommRing B] [Algebra K[X] B]
    (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
    (hb0 : b 0 = 1) (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → ((b.repr (b i * b j)) k).natDegree ≤ d i + d j - d k)
    (hinf : ∃ τ : Fin (n + 1) → Fin (n + 1) → K,
      IsUnit (Matrix.det (Matrix.of τ)) ∧
      (∀ j, τ j 0 = 1) ∧
      ∀ j i i', i ≠ 0 → i' ≠ 0 →
        τ j i * τ j i' = ∑ k, ((b.repr (b i * b i')) k).coeff (d i + d i' - d k) * τ j k) :
    Algebra.discr K[X] b ≠ 0 := by
  obtain ⟨τ, hτu, hτ0, hτm⟩ := hinf
  exact DiscSplitSol.main b d hb0 hd0 hd hdeg τ hτu hτ0 hτm
end AlgebraicCurves.FunctionFields.Proofs.Discr_ne_zero_of_normalForm_split
end ProofImplementation

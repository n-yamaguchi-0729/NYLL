/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
public import StacksFrontier.RingTheory.Derivation.Determinant

/-! # The logarithmic derivative of a norm -/

public section

open Module

section

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the determinant line, changing the frame by `M` contributes
only the trace of the difference `N` of the two connection matrices.
Jacobi's formula applies even if `M` is singular. -/
private theorem det_of_connection_change (d : Derivation R F F) (M T N : Matrix ι ι F)
    (changeFrame : M.map d + T * M = M * (T + N)) :
    d M.det = M.det * N.trace := by
  have eq := congrArg (fun X : Matrix ι ι F => (M.adjugate * X).trace) changeFrame
  rw [Matrix.mul_add, Matrix.trace_add, ← d.map_det,
    ← Matrix.mul_assoc M.adjugate T M, Matrix.trace_mul_cycle M.adjugate T M,
    Matrix.mul_adjugate, ← Matrix.mul_assoc M.adjugate M, Matrix.adjugate_mul] at eq
  simp only [smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    mul_add] at eq
  rw [add_comm (d M.det)] at eq
  exact add_left_cancel eq

variable {L : Type*} [Field L] [Algebra R L] [Algebra F L]

omit [Fintype ι] [DecidableEq ι] in
/-- Subtracting the linear map that differentiates the frame leaves
entrywise differentiation of coordinates. -/
private theorem coordinate_rule [Finite ι] (b : Basis ι F L) (d : Derivation R F F)
    (δ : Derivation R L L) (compat : ∀ a, δ (algebraMap F L a) = algebraMap F L (d a))
    (T : L →ₗ[F] L) (frame : ∀ j, T (b j) = δ (b j)) (i : ι) (x : L) :
    d (b.coord i x) + b.coord i (T x) = b.coord i (δ x) := by
  classical
  let := Fintype.ofFinite ι
  have pure (a : F) (j : ι) : δ (a • b j) = d a • b j + a • T (b j) := by
    rw [frame, Algebra.smul_def a (b j), Algebra.smul_def (d a) (b j),
      Algebra.smul_def a (δ (b j)), δ.leibniz, compat]
    simp only [smul_eq_mul, mul_comm, add_comm]
  rw [← b.sum_repr x]
  simp only [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have fixed : d (b.coord i (b j)) = 0 := by
    rw [Basis.coord_apply, Basis.repr_self_apply]
    split
    · exact d.map_one_eq_zero
    · exact map_zero d
  rw [pure]
  simp only [map_add, LinearMap.map_smul, smul_eq_mul, d.leibniz, fixed, zero_mul,
    add_zero, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem norm_derivative [Finite ι] (b : Basis ι F L) (d : Derivation R F F)
    (δ : Derivation R L L) (compat : ∀ a, δ (algebraMap F L a) = algebraMap F L (d a))
    (x : L) (nz : x ≠ 0) :
    d (Algebra.norm F x) = Algebra.norm F x * Algebra.trace F L (x⁻¹ * δ x) := by
  classical
  let := Fintype.ofFinite ι
  let T : L →ₗ[F] L := b.constr F (fun j => δ (b j))
  have frame (j : ι) : T (b j) = δ (b j) := b.constr_basis F _ j
  rw [Algebra.norm_eq_matrix_det b, Algebra.trace_eq_matrix_trace b]
  apply det_of_connection_change d _ (LinearMap.toMatrix b b T)
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, ← map_add,
    ← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LinearMap.add_apply]
  change d (b.coord i (x * b j)) + b.coord i (T (x * b j)) =
    b.coord i (x * (T (b j) + x⁻¹ * δ x * b j))
  rw [coordinate_rule b d δ compat T frame, frame, δ.leibniz, mul_add,
    ← mul_assoc x (x⁻¹ * δ x), mul_inv_cancel_left₀ nz]
  simp only [smul_eq_mul, mul_comm]

end

theorem Algebra.trace_inv_mul_derivation_eq_inv_norm_mul_derivation_norm {R F F' : Type*}
  [CommRing R] [Field F] [Field F'] [Algebra R F] [Algebra R F'] [Algebra F F'] (d : Derivation R F
  F) (d' : Derivation R F' F') (hd : ∀ x : F, d' (algebraMap F F' x) = algebraMap F F' (d x)) (h :
  F') : Algebra.trace F F' (h⁻¹ * d' h) = (Algebra.norm F h)⁻¹ * d (Algebra.norm F h) := by
  by_cases finite : Module.Finite F F'
  · by_cases nz : h = 0
    · subst h
      simp only [inv_zero, zero_mul, Algebra.norm_zero, map_zero]
    have nonzero : Algebra.norm F h ≠ 0 := Algebra.norm_ne_zero_iff.mpr nz
    rw [eq_inv_mul_iff_mul_eq₀ nonzero]
    exact (norm_derivative (Module.finBasis F F') d d' hd h nz).symm
  · have none : ¬ ∃ s : Finset F', Nonempty (Basis s F F') := by
      rintro ⟨_, ⟨b⟩⟩
      exact finite (Module.Finite.of_basis b)
    rw [Algebra.trace_eq_zero_of_not_exists_basis F none, LinearMap.zero_apply,
      Algebra.norm_eq_one_of_not_module_finite finite, d.map_one_eq_zero, mul_zero]

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Simplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mesh of a barycentric subdivision

The diameter bound on the vertices of an affine simplex holds throughout
its image. In dimension `n` each piece of the barycentric subdivision
improves this bound by a factor `n / (n + 1)`. We measure diameter in
the maximum norm on barycentric coordinates.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Subdivision

variable {m n : ℕ} {f : Affine m n} {r : ℝ}

/-- Coordinatewise diameter bound on the vertices of an affine simplex. -/
def VertexBound (f : Affine m n) (r : ℝ) : Prop :=
  ∀ (i j : Fin (m + 1)) (k : Fin (n + 1)),
    |(f (.single i)).weights k - (f (.single j)).weights k| ≤ r

private theorem weighted_sub (x : Simplex m) (f : Affine m n) (k : Fin (n + 1)) (a : ℝ) :
    (f x).weights k - a =
      ∑ i, x.weights i * ((f (.single i)).weights k - a) := by
  simp only [weights_affine f x, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_weights, one_mul]

private theorem weighted_bound (f : Affine m n) (k : Fin (n + 1)) (a : ℝ)
    (h : ∀ i, |(f (.single i)).weights k - a| ≤ r) (x : Simplex m) :
    |(f x).weights k - a| ≤ r := by
  rw [weighted_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, x.weights i * r := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (x.nonneg i)]
      exact mul_le_mul_of_nonneg_left (h i) (x.nonneg i)
    _ = r := by rw [← Finset.sum_mul, sum_weights, one_mul]

/-- The bound extends from vertices to arbitrary points in the simplex. -/
theorem VertexBound.apply (h : VertexBound f r) (x y : Simplex m) (k : Fin (n + 1)) :
    |(f x).weights k - (f y).weights k| ≤ r := by
  refine weighted_bound f k _ (fun i ↦ ?_) x
  rw [abs_sub_comm]
  exact weighted_bound f k _ (fun j ↦ h j i k) y

/-- The diameter of the standard simplex in the maximum norm is at most one. -/
theorem vertexBound_id (m : ℕ) :
    VertexBound (ConvexSpace.AffineMap.id (Simplex m)) 1 := by
  intro i j k
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (StdSimplex.weights_nonneg k)).trans (StdSimplex.weights_apply_le_one _ k),
     (sub_le_self _ (StdSimplex.weights_nonneg k)).trans (StdSimplex.weights_apply_le_one _ k)⟩

/-- The factor by which barycentric subdivision decreases the mesh in
dimension `m`. -/
noncomputable def ratio (m : ℕ) : ℝ := (m : ℝ) / (m + 1)

theorem ratio_nonneg (m : ℕ) : 0 ≤ ratio m :=
  div_nonneg (by positivity) (by positivity)

theorem ratio_lt_one (m : ℕ) : ratio m < 1 :=
  (div_lt_one (by positivity)).mpr (lt_add_one _)

private theorem ratio_le_succ (m : ℕ) : ratio m ≤ ratio (m + 1) := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
  linarith

private theorem VertexBound.barycenter_vertex (h : VertexBound f r) (j : Fin (m + 1))
    (k : Fin (n + 1)) :
    |(f StdSimplex.barycenter).weights k - (f (.single j)).weights k| ≤ ratio m * r := by
  rw [weighted_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), sub_self, mul_zero, abs_zero, add_zero]
  calc
    _ ≤ ∑ _i ∈ Finset.univ.erase j, ((m : ℝ) + 1)⁻¹ * r := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (StdSimplex.weights_nonneg _),
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (h i j k) (by positivity)
    _ = ratio m * r := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, ratio, div_eq_mul_inv, mul_assoc]

/-- Distances from the barycenter enjoy the improved bound regardless
of which face contains the second point. -/
theorem VertexBound.barycenter (h : VertexBound f r) (x : Simplex m) (k : Fin (n + 1)) :
    |(f StdSimplex.barycenter).weights k - (f x).weights k| ≤ ratio m * r := by
  rw [abs_sub_comm]
  refine weighted_bound f k _ (fun i ↦ ?_) x
  rw [abs_sub_comm]
  exact h.barycenter_vertex i k

/-- Top-dimensional pieces of the barycentric subdivision, constructed
by coning the subdivided faces from the barycenter. -/
inductive Piece : {m : ℕ} → Affine m m → Prop where
  /-- A zero-dimensional simplex has a single piece. -/
  | zero : Piece (ConvexSpace.AffineMap.id (Simplex 0))
  /-- Cone a piece of the face opposite a vertex from the barycenter. -/
  | succ {m : ℕ} {g : Affine m m} (hg : Piece g) (i : Fin (m + 2)) :
      Piece (((face i).comp g).cone StdSimplex.barycenter)

/-- A barycentric piece of an affine simplex has strictly smaller mesh
whenever the original bound is positive. -/
theorem Piece.vertexBound {g : Affine m m} (hg : Piece g) (h : VertexBound f r) :
    VertexBound (f.comp g) (ratio m * r) := by
  induction hg with
  | zero =>
    intro i j k
    rw [@Subsingleton.elim (Fin 1) _ i j, sub_self, abs_zero]
    exact mul_nonneg (ratio_nonneg _) ((abs_nonneg _).trans (h 0 0 0))
  | @succ m g _ i ih =>
    have hr : 0 ≤ r := (abs_nonneg _).trans (h 0 0 0)
    have h' : VertexBound (f.comp (face i)) r := fun a b k ↦ h.apply _ _ k
    have h'' := ih h'
    intro a b k
    obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ a <;>
      obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ b
    · rw [sub_self, abs_zero]
      exact mul_nonneg (ratio_nonneg _) hr
    · simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexSpace.AffineMap.cone_single_zero, ConvexSpace.AffineMap.cone_single_succ]
      exact h.barycenter _ _
    · rw [abs_sub_comm]
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexSpace.AffineMap.cone_single_zero, ConvexSpace.AffineMap.cone_single_succ]
      exact h.barycenter _ _
    · simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexSpace.AffineMap.cone_single_succ]
      exact (h'' a b k).trans (mul_le_mul_of_nonneg_right (ratio_le_succ m) hr)

end EtaleHomotopy.Subdivision

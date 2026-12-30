/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Weights

/-!
# Mesh of the edgewise grid

For two interlacing tuples the sum of the increases in their entries
is at most the dimension. Averaging therefore bounds the difference
of any one barycentric coordinate by the dimension divided by the
grid size. This estimate also applies after every simplicial operator.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.Grid

open Subdivision

variable {n m r : ℕ}

private theorem sum_gaps {a b : Fin r → Fin (n + 1)}
    (h : ∀ i j, i < j → b i ≤ a j) :
    ∑ i, ((b i).val - ((a i).val : ℝ)) ≤ n := by
  cases r with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.cast_nonneg _
  | succ r =>
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun i ↦ ((a i).val : ℝ))]
    have hu : ∑ i : Fin r, ((b i.castSucc).val : ℝ) ≤ ∑ i : Fin r, ((a i.succ).val : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by
        exact_mod_cast (show (b i.castSucc).val ≤ (a i.succ).val from
          h i.castSucc i.succ Fin.castSucc_lt_succ)
    have he : ((b (Fin.last r)).val : ℝ) ≤ n :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ (b (Fin.last r)).isLt)
    linarith only [hu, he, Nat.cast_nonneg (α := ℝ) (a 0).val]

private theorem gap {a b : Fin (n + 1)} (h : a ≤ b) (i : Fin (n + 1)) :
    |(if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)| ≤
      (b.val : ℝ) - a.val := by
  rcases h.eq_or_lt with rfl | h
  · rw [sub_self, abs_zero, sub_self]
  · have he : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast h
    have h1 : (1 : ℝ) ≤ (b.val : ℝ) - a.val := by linarith only [he]
    apply le_trans _ h1
    split <;> split <;> norm_num

variable [NeZero r]

/-- A grid vertex is the average of the vertices listed in its tuple. -/
def node (a : Tuple r n) : Simplex n :=
  StdSimplex.map (ofLex a) StdSimplex.barycenter

theorem node_map (a : Tuple r n) (f : Fin (n + 1) → Fin (m + 1)) :
    StdSimplex.map f (node a) = node (reindex f a) :=
  (StdSimplex.map_comp _ _ _).symm

theorem node_weights (a : Tuple r n) (i : Fin (n + 1)) :
    (node a).weights i = (∑ k, if i = ofLex a k then (1 : ℝ) else 0) / r := by
  rw [node, weights_map_sum, ← Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [StdSimplex.weights_barycenter_apply, Fintype.card_fin, one_mul]

private theorem node_bound_aux {a b : Tuple r n}
    (hle : ∀ k, ofLex a k ≤ ofLex b k)
    (h : ∀ i j, i < j → ofLex b i ≤ ofLex a j) (i : Fin (n + 1)) :
    |(node a).weights i - (node b).weights i| ≤ (n : ℝ) / r := by
  rw [node_weights, node_weights, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ gap (hle k) i).trans (sum_gaps h))

/-- A uniform diameter bound on grid vertices supported at a point, also
after pushing the vertices along a monotone map. -/
theorem node_bound {x : Simplex n} {a b : Tuple r n}
    (ha : (weights r x).weights a ≠ 0) (hb : (weights r x).weights b ≠ 0)
    {f : Fin (n + 1) → Fin (m + 1)} (hf : Monotone f) (i : Fin (m + 1)) :
    |(StdSimplex.map f (node a)).weights i - (StdSimplex.map f (node b)).weights i| ≤
      (m : ℝ) / r := by
  have sa := offsets_nonempty ha
  have sb := offsets_nonempty hb
  rw [node_map, node_map]
  rcases le_total a b with e | e
  · exact node_bound_aux (fun k ↦ hf (entry_le sa sb e k))
      (fun _ _ h ↦ hf (interlace sb sa h)) i
  · rw [abs_sub_comm]
    exact node_bound_aux (fun k ↦ hf (entry_le sb sa e k))
      (fun _ _ h ↦ hf (interlace sa sb h)) i

end EtaleHomotopy.Grid

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Scale
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Boundary

/-!
# Radial coordinates identifying the cube and the simplex

The first barycentric coordinate is one minus the maximum cube
coordinate. The remaining coordinates are the radial rescaling
of the original coordinates to have that maximum as their sum.
-/

@[expose] public section

noncomputable section

open Convexity
open scoped unitInterval

namespace EtaleHomotopy.CellLift

open Subdivision Scale

variable {m : ℕ} [NeZero m]

/-- The underlying real coordinates. -/
def values (x : Fin m → I) (i : Fin m) : ℝ := (x i).val

omit [NeZero m] in
theorem values_nonneg (x : Fin m → I) (i : Fin m) : 0 ≤ values x i := (x i).property.1

theorem peak_le_one (x : Fin m → I) : peak (values x) ≤ 1 :=
  Finset.sup'_le _ _ (fun i _ ↦ (x i).property.2)

/-- Barycentric coordinates of a cubical point. -/
def toSimplex (x : Fin m → I) : Simplex m where
  weights := Finsupp.equivFunOnFinite.symm
    (Fin.cons (α := fun _ ↦ ℝ) (1 - peak (values x)) (shrink (values x)))
  nonneg i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact sub_nonneg.mpr (peak_le_one x)
    · exact shrink_nonneg _ (values_nonneg x) _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
    change 1 - peak (values x) + (∑ j, shrink (values x) j) = 1
    rw [sum_shrink _ (values_nonneg x), sub_add_cancel]

theorem toSimplex_zero (x : Fin m → I) : (toSimplex x).weights 0 = 1 - peak (values x) := rfl

theorem toSimplex_succ (x : Fin m → I) (i : Fin m) :
    (toSimplex x).weights i.succ = shrink (values x) i := rfl

/-- Barycentric coordinates except the first. -/
def rest (y : Simplex m) (i : Fin m) : ℝ := y.weights i.succ

omit [NeZero m] in
theorem rest_nonneg (y : Simplex m) (i : Fin m) : 0 ≤ rest y i := y.nonneg i.succ

omit [NeZero m] in
theorem sum_rest (y : Simplex m) : (∑ i, rest y i) = 1 - y.weights 0 := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact (Fin.sum_univ_succ y.weights).symm.trans (sum_weights y)

/-- Inverse cubical coordinates. -/
def fromSimplex (y : Simplex m) (i : Fin m) : I :=
  ⟨expand (rest y) i, expand_nonneg _ (rest_nonneg y) i, by
    refine (le_peak (expand (rest y)) i).trans ?_
    rw [peak_expand _ (rest_nonneg y), sum_rest]
    exact sub_le_self _ (y.nonneg 0)⟩

theorem from_to (x : Fin m → I) : fromSimplex (toSimplex x) = x := by
  funext i
  exact Subtype.ext (congrFun (expand_shrink _ (values_nonneg x)) i)

theorem to_from (y : Simplex m) : toSimplex (fromSimplex y) = y := by
  refine StdSimplex.ext (Finsupp.ext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i)
  · change 1 - peak (expand (rest y)) = y.weights 0
    rw [peak_expand _ (rest_nonneg y), sum_rest, sub_sub_cancel]
  · exact congrFun (shrink_expand _ (rest_nonneg y)) j

/-- The radial coordinates are inverse bijections. -/
def cubeEquiv (m : ℕ) [NeZero m] : (Fin m → I) ≃ Simplex m :=
  ⟨toSimplex, fromSimplex, from_to, to_from⟩

end EtaleHomotopy.CellLift

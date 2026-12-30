/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Barycentric

/-!
# Multiplicative transport on barycentric pieces

The six cocycle identities on the small triangles give the cocycle
identity on the original triangle when edge transport is computed by
composition through the midpoint. No commutativity is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Subdivision

variable {X : TopCat.{u}} {G : Type v} [Group G]

/-- The two halves end at the original endpoints. -/
theorem half_target (i : Fin 2) : (half i).comp (face 0) = face i :=
  ConvexSpace.toSSet.δ_zero StdSimplex.barycenter (face i)

/-- Both halves begin at the same midpoint. -/
theorem half_source (i : Fin 2) :
    (half i).comp (face 1) = ConvexSpace.AffineMap.const StdSimplex.barycenter := by
  apply StdSimplex.affineMap_ext
  intro j
  have e : (1 : Fin 2).succAbove 0 = 0 := by decide
  rw [@Subsingleton.elim (Fin 1) _ j 0, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    face_vertex, e]
  exact ConvexSpace.AffineMap.cone_single_zero _ _

/-- Transport labels satisfying the triangle identity at one specified simplex. -/
def FlatAt (c : TopCat.toSSet.obj X _⦋1⦌ → G) (t : TopCat.toSSet.obj X _⦋2⦌) : Prop :=
  c (restrict t (face 1)) = c (restrict t (face 0)) * c (restrict t (face 2))

/-- Express the triangle identity on a cone in terms of its two radial edges. -/
theorem flat_cone {n : ℕ} (c : TopCat.toSSet.obj X _⦋1⦌ → G)
    (t : TopCat.toSSet.obj X _⦋n⦌) (f : Affine 1 n) (p : Simplex n)
    (h : FlatAt c (restrict t (f.cone p))) :
    c (restrict t ((f.comp (face 0)).cone p)) =
      c (restrict t f) * c (restrict t ((f.comp (face 1)).cone p)) := by
  unfold FlatAt at h
  rw [← restrict_comp, ← restrict_comp, ← restrict_comp, cone_face_zero] at h
  exact (congrArg (fun g ↦ c (restrict t g)) (cone_face_succ f p 0).symm).trans
    (h.trans (congrArg (fun g ↦ c (restrict t f) * c (restrict t g))
      (cone_face_succ f p 1)))

/-- Splitting an edge at its midpoint respects a multiplicative transport law. -/
theorem flat_half (c : TopCat.toSSet.obj X _⦋1⦌ → G) (e : TopCat.toSSet.obj X _⦋1⦌)
    (h : FlatAt c (restrict e
      ((ConvexSpace.AffineMap.id (Simplex 1)).cone StdSimplex.barycenter))) :
    c e = c (restrict e (half 0)) * (c (restrict e (half 1)))⁻¹ :=
  (eq_mul_inv_iff_mul_eq).mpr
    (flat_cone c e (ConvexSpace.AffineMap.id _) StdSimplex.barycenter h).symm

/-- A radial edge from the center of the triangle to an endpoint of a face. -/
def spoke (k : Fin 3) (i : Fin 2) : Affine 1 2 :=
  ((face k).comp (face i)).cone StdSimplex.barycenter

/-- Adjacent sectors have a common radial side. -/
theorem sector_flat (c : TopCat.toSSet.obj X _⦋1⦌ → G) (t : TopCat.toSSet.obj X _⦋2⦌)
    (k : Fin 3) (i : Fin 2) (h : FlatAt c (restrict t (sector k i))) :
    c (restrict t (spoke k i)) =
      c (restrict (restrict t (face k)) (half i)) *
      c (restrict t (((face k).comp (ConvexSpace.AffineMap.const
        (StdSimplex.barycenter : Simplex 1))).cone StdSimplex.barycenter)) := by
  have e := flat_cone c t ((face k).comp (half i)) StdSimplex.barycenter h
  have a (j : Fin 2) : ((face k).comp (half i)).comp (face j) =
      (face k).comp ((half i).comp (face j)) := rfl
  rw [a, a, half_target, half_source] at e
  exact e

/-- Spokes agree whenever they connect the center to the same endpoint. -/
theorem spoke_eq {k l : Fin 3} {i j : Fin 2}
    (h : k.succAbove (i.succAbove 0) = l.succAbove (j.succAbove 0)) :
    spoke k i = spoke l j := by
  refine congrArg (fun f : Affine 0 2 ↦ f.cone StdSimplex.barycenter) ?_
  apply StdSimplex.affineMap_ext
  intro z
  simp only [@Subsingleton.elim (Fin 1) _ z 0, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, face_vertex, h]

/-- If the cocycle identity holds on all six sectors and each edge label
is recovered from its two halves, it holds on the entire triangle. -/
theorem flat_sectors (c : TopCat.toSSet.obj X _⦋1⦌ → G)
    (split : ∀ e, c e = c (restrict e (half 0)) * (c (restrict e (half 1)))⁻¹)
    (t : TopCat.toSSet.obj X _⦋2⦌) (h : ∀ k i, FlatAt c (restrict t (sector k i))) :
    FlatAt c t := by
  have e (k : Fin 3) : c (restrict t (face k)) =
      c (restrict t (spoke k 0)) * (c (restrict t (spoke k 1)))⁻¹ := by
    rw [split (restrict t (face k)), sector_flat c t k 0 (h k 0),
      sector_flat c t k 1 (h k 1), mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  unfold FlatAt
  rw [e, e, e, spoke_eq (k := 0) (i := 0) (l := 1) (j := 0) (by decide),
    spoke_eq (k := 0) (i := 1) (l := 2) (j := 0) (by decide),
    spoke_eq (k := 1) (i := 1) (l := 2) (j := 1) (by decide), mul_assoc, inv_mul_cancel_left]

end EtaleHomotopy.Subdivision

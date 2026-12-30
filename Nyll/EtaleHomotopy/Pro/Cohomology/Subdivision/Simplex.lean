/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.ToSSet
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Affine maps between topological standard simplices

The coordinates of an affine map are weighted sums of its values at
the vertices. This gives continuity and allows us to precompose a
singular simplex with an arbitrary affine simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u

namespace EtaleHomotopy.Subdivision

/-- The real standard simplex of dimension `n`. -/
abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

/-- Affine simplices in the real standard simplex. -/
abbrev Affine (m n : ℕ) := ConvexSpace.AffineMap ℝ (Simplex m) (Simplex n)

variable {l m n : ℕ}

/-- An affine face inclusion, omitting vertex `i`. -/
def face (i : Fin (n + 2)) : Affine n (n + 1) :=
  StdSimplex.affineMap i.succAbove

/-- A finite sum over all the barycentric coordinates is one. -/
theorem sum_weights (x : Simplex n) : ∑ i, x.weights i = 1 :=
  (Finsupp.sum_fintype x.weights (fun _ t ↦ t) (fun _ ↦ rfl)).symm.trans x.total

/-- An affine map is the barycentric combination of its vertices,
evaluated here in each coordinate. -/
theorem weights_affine (f : Affine m n) (x : Simplex m) (k : Fin (n + 1)) :
    (f x).weights k = ∑ i, x.weights i * (f (.single i)).weights k := by
  have e : f x = iConvexComb x (fun i ↦ f (.single i)) :=
    (congrArg f (StdSimplex.iConvexComb_single x).symm).trans
      (f.isAffineMap.map_iConvexComb x StdSimplex.single)
  rw [e, iConvexComb, StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (h := fun (d : Simplex n) (r : ℝ) ↦ r • d.weights)
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _), Finsupp.sum_apply]
  exact Finsupp.sum_fintype x.weights (fun i r ↦ r * (f (.single i)).weights k)
    (fun i ↦ zero_mul _)

/-- Every affine map between finite-dimensional standard simplices is continuous. -/
@[fun_prop]
theorem continuous_affine (f : Affine m n) : Continuous f := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff.mpr
  refine continuous_pi fun k ↦ ?_
  change Continuous (fun x ↦ (f x).weights k)
  rw [show (fun x ↦ (f x).weights k) = _ from funext (fun x ↦ weights_affine f x k)]
  fun_prop

variable {X Y : TopCat.{u}}

/-- Restrict a singular simplex along an affine map. -/
def restrict (x : TopCat.toSSet.obj X _⦋n⦌) (f : Affine m n) : TopCat.toSSet.obj X _⦋m⦌ :=
  (TopCat.toSSetObjEquiv X _).symm
    (((TopCat.toSSetObjEquiv X _) x).comp ⟨f, continuous_affine f⟩)

/-- Restriction along the identity does not change the singular simplex. -/
theorem restrict_id (x : TopCat.toSSet.obj X _⦋n⦌) :
    restrict x (ConvexSpace.AffineMap.id _) = x := rfl

/-- Iterated restriction is restriction along the composite. -/
theorem restrict_comp (x : TopCat.toSSet.obj X _⦋n⦌) (f : Affine m n) (g : Affine l m) :
    restrict x (f.comp g) = restrict (restrict x f) g := rfl

/-- Affine face restrictions agree with the ordinary faces of a singular simplex. -/
theorem restrict_face (x : TopCat.toSSet.obj X _⦋n + 1⦌) (i : Fin (n + 2)) :
    restrict x (face i) = (TopCat.toSSet.obj X).δ i x := rfl

/-- Affine restriction commutes with postcomposition by a continuous map. -/
theorem restrict_map (g : X ⟶ Y) (x : TopCat.toSSet.obj X _⦋n⦌) (f : Affine m n) :
    restrict ((TopCat.toSSet.map g).app _ x) f =
      (TopCat.toSSet.map g).app _ (restrict x f) := rfl

end EtaleHomotopy.Subdivision

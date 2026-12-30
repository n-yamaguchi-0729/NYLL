/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Cover
public import Mathlib.Geometry.Convex.ConvexSpace.ToSSet

/-!
# Barycentric induction for singular simplices

The uniform mesh estimate gives an induction principle for any
property of a singular simplex that passes from its barycentric pieces
to the entire simplex. The two halves of an edge are oriented from
the midpoint towards the endpoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Subdivision

variable {X : TopCat.{u}} {I : Type v} (U : I → Set X)
  (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)

include ho hc in
/-- Prove a property on every singular simplex by checking small simplices
and showing that the property follows from the corresponding properties of the pieces. -/
theorem induction_pieces {n : ℕ} (P : TopCat.toSSet.obj X _⦋n⦌ → Prop)
    (small : ∀ x, x ∈ (smallSimplices U).obj _ → P x)
    (step : ∀ x, (∀ g : Affine n n, Piece g → P (restrict x g)) → P x)
    (x : TopCat.toSSet.obj X _⦋n⦌) : P x := by
  obtain ⟨l, hl⟩ := exists_subdivision_depth U ho hc x
  suffices aux : ∀ m k : ℕ, m + k = l → ∀ f : Affine n n,
      VertexBound f (ratio n ^ k) → P (restrict x f) by
    exact aux l 0 (Nat.add_zero _) (ConvexSpace.AffineMap.id _)
      (by rw [pow_zero]; exact vertexBound_id n)
  intro m
  induction m with
  | zero =>
    intro k e f hf
    rw [zero_add] at e
    subst k
    exact small _ (hl f hf)
  | succ m ih =>
    intro k e f hf
    apply step
    intro g hg
    apply ih (k + 1) (by omega) (f.comp g)
    rw [pow_succ']
    exact hg.vertexBound hf

variable {n : ℕ}

/-- The face of a cone opposite its cone vertex is its base. -/
theorem cone_face_zero (f : Affine 1 n) (y : Simplex n) :
    (f.cone y).comp (face 0) = f :=
  ConvexSpace.toSSet.δ_zero y f

/-- On vertices, the inclusion of a face skips the omitted index. -/
theorem face_vertex {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1)) :
    (face i) (.single j) = .single (i.succAbove j) :=
  StdSimplex.map_single _ _

/-- The two remaining faces of a cone on an edge join the cone vertex to the endpoints. -/
theorem cone_face_succ (f : Affine 1 n) (y : Simplex n) (i : Fin 2) :
    (f.cone y).comp (face i.succ) = (f.comp (face i)).cone y := by
  apply StdSimplex.affineMap_ext
  intro j
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
  · simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, face_vertex,
      Fin.succ_succAbove_zero, ConvexSpace.AffineMap.cone_single_zero]
  · simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, face_vertex,
      Fin.succ_succAbove_succ, ConvexSpace.AffineMap.cone_single_succ]

/-- Half of an edge, from its center to the vertex opposite `i`. -/
def half (i : Fin 2) : Affine 1 1 := (face i).cone StdSimplex.barycenter

/-- Each half is a barycentric piece of the interval. -/
theorem piece_half (i : Fin 2) : Piece (half i) := Piece.zero.succ i

/-- One of the six triangles in a barycentric subdivision. -/
def sector (k : Fin 3) (i : Fin 2) : Affine 2 2 :=
  ((face k).comp (half i)).cone StdSimplex.barycenter

/-- Each sector is a barycentric piece of the triangle. -/
theorem piece_sector (k : Fin 3) (i : Fin 2) : Piece (sector k i) :=
  (piece_half i).succ k

end EtaleHomotopy.Subdivision

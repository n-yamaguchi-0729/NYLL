/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.Attachment
public import Nyll.EtaleHomotopy.Whitehead.Low.EdgeModel

/-!
# Filling the relative triangles

For an edge map realizing the prescribed cocycle the triangle condition
in the target group lifts to composition in the fundamental groupoid.
In a Kan complex this gives an actual filler with all three edges fixed.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Whitehead

variable {A B K : SSet.{u}} {i : A ⟶ B} {G : Type v} [Group G]

/-- Map an edge, with its endpoints, using a map defined on the relative one-skeleton. -/
def mapRelativeEdge (g : (skeletonOfMono i 2 : SSet) ⟶ K)
    {x y : B _⦋0⦌} (e : B.Edge x y) :
    K.Edge ((r i 1 ≫ g).app _ (skeletonSimplex i x))
      ((r i 1 ≫ g).app _ (skeletonSimplex i y)) :=
  (SSet.Edge.mk (X := (skeletonOfMono i 2 : SSet)) (skeletonSimplex i e.edge)
    (x₀ := (r i 1).app _ (skeletonSimplex i x)) (x₁ := (r i 1).app _ (skeletonSimplex i y))
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)).map g

theorem mapRelativeEdge_edge (g : (skeletonOfMono i 2 : SSet) ⟶ K)
    {x y : B _⦋0⦌} (e : B.Edge x y) :
    (mapRelativeEdge g e).edge = g.app _ (skeletonSimplex i e.edge) := rfl

variable [KanComplex K] (c : EdgeCocycle G K) [c.monodromy.Faithful]
  (b : EdgeCocycle G B) (g : (skeletonOfMono i 2 : SSet) ⟶ K)
  (hg : ∀ e : B _⦋1⦌, c.c (g.app _ (skeletonSimplex i e)) = b.c e)

include hg in
/-- The cocycle identity supplies a filler for the image of a triangle boundary. -/
theorem exists_relative_triangle (t : B _⦋2⦌) :
    ∃ z : K _⦋2⦌, ∀ j : Fin 3, K.δ j z = g.app _ (skeletonSimplex i (B.δ j t)) := by
  obtain ⟨_, _, _, e, f, a, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  obtain ⟨l⟩ := exists_triangle_with_labels c (mapRelativeEdge g e) (mapRelativeEdge g f)
    (mapRelativeEdge g a) (by
      rw [mapRelativeEdge_edge, mapRelativeEdge_edge, mapRelativeEdge_edge, hg, hg, hg]
      exact (b.triangle h).symm)
  refine ⟨l.simplex, fun j ↦ ?_⟩
  fin_cases j
  · exact l.d₀.trans (congrArg (fun u ↦ g.app _ (skeletonSimplex i u)) h.d₀.symm)
  · exact l.d₁.trans (congrArg (fun u ↦ g.app _ (skeletonSimplex i u)) h.d₁.symm)
  · exact l.d₂.trans (congrArg (fun u ↦ g.app _ (skeletonSimplex i u)) h.d₂.symm)

include hg in
/-- Extend a map realizing a cocycle on the relative one-skeleton across all triangles. -/
theorem exists_attach_triangles :
    ∃ h : (skeletonOfMono i 3 : SSet) ⟶ K, r i 2 ≫ h = g := by
  choose z hz using fun a : Cell i 2 ↦ exists_relative_triangle c b g hg a.simplex
  obtain ⟨h, e, _⟩ := exists_attach_faces (d := 1) g z hz
  exact ⟨h, e⟩

end EtaleHomotopy.Whitehead

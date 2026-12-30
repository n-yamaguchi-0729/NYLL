/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedFrame
public import Nyll.EtaleHomotopy.Comparison.VertexCover

/-!
# The two vertex charts over the edges

On the intersection over the edges, the difference of the two origins
is the transport label of the principal fibration. Equivariant functions
therefore have the prescribed transition.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration.Associated

open Labels RightSpace SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G]
  (P : PrincipalFibration G X) {S : Type u} (ρ : G →* Aut S) {U : SimplicialHypercover X}
  (e : P.descent.Frame U.augmentation)

/-- The open map from an edge to one of its endpoints. -/
abbrev edgeEndpoint (U : SimplicialHypercover X) (i : Fin 2) :
    U.diagonalOpen (op ⦋1⦌) ⟶ U.vertexOpen :=
  ((diagonalOpens X).obj U).map (SimplexCategory.δ i).op

theorem vertex_edge (i : Fin 2) :
    vertex P (edgeEndpoint U i) = lift P (U.diagonalOpen (op ⦋1⦌)) ≫ P.Y.δ i := by
  unfold vertex edgeEndpoint
  erw [diagonalOpen_map_base]
  rfl

/-- The coordinate of the source origin in the target chart. -/
theorem coordinate_edge :
    pull (origin P e (edgeEndpoint U 1)) (coordinate P e (edgeEndpoint U 0)) = e.word := by
  let W := U.diagonalOpen (op ⦋1⦌)
  let a := origin P e (edgeEndpoint U 1)
  apply Eq.symm
  apply e.carries.unique
  apply (P.rel_iff _ _ _).mpr
  refine ⟨a ≫ lift P W, ?_, ?_, ?_⟩
  · erw [Category.assoc, ← SiteMap.fst_hom, origin_base_assoc]
    rfl
  · erw [Category.assoc, ← vertex_edge, origin_vertex]
    rfl
  · have h := congrArg (a ≫ ·) (coordinate_shift P e (edgeEndpoint U 0))
    erw [comp_shift, origin_base_assoc] at h
    erw [Category.assoc, ← vertex_edge]
    exact h.symm

/-- Applying the transport element at an edge carries the value in the
source chart to the value in the target chart. -/
theorem edgeLabelInChart (v : (P.associatedSheaf ρ).obj.obj (op (U.diagonalOpen (op ⦋1⦌))))
    (z : U.diagonal _⦋1⦌) :
    (ρ (e.word z)).asIso.hom (labelAtOrigin P ρ e (edgeEndpoint U 1) v z) =
      labelAtOrigin P ρ e (edgeEndpoint U 0) v z := by
  have h := valueViaCoordinate P ρ e (edgeEndpoint U 0) v (origin P e (edgeEndpoint U 1) z)
  erw [← pull_apply _ (coordinate P e (edgeEndpoint U 0)), coordinate_edge,
    ← Scheme.Hom.comp_apply, origin_base] at h
  exact (congrArg (ρ (e.word z)).asIso.hom h).trans
    (ConcreteCategory.congr_hom (ρ (e.word z)).asIso.inv_hom_id
      (labelAtOrigin P ρ e (edgeEndpoint U 0) v z))

end EtaleHomotopy.PrincipalFibration.Associated

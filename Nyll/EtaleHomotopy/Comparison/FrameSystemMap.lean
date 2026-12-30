/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameSystem

/-!
# Coefficient maps in vertex coordinates

Maps of trivialized sheaves give maps of local systems. In particular,
the isomorphism class does not depend on the choice of trivialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful] {F G H : (EtaleOpen X)ᵒᵖ ⥤ C} {A B M : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (d : EtaleFrame G U.vertexOpen (T.obj B))
  (p : EtaleFrame H U.vertexOpen (T.obj M))

/-- A map of coefficients in the trivializations on one simplex. -/
def vertexCoordinate (φ : F ⟶ G) {s : SimplexCategoryᵒᵖ}
    (x : (components.obj U.diagonal).obj s) : A ⟶ B :=
  T.preimage (e.coordinate d φ (U.firstVertexMap s) (U.firstVertexMap s) x)

omit [T.Faithful] in
@[reassoc]
theorem eval_vertexCoordinate (φ : F ⟶ G) {s : SimplexCategoryᵒᵖ}
    (x : (components.obj U.diagonal).obj s) :
    e.eval (U.firstVertexMap s) x ≫ T.map (vertexCoordinate U T e d φ x) =
      φ.app (op (U.diagonalOpen s)) ≫ d.eval (U.firstVertexMap s) x := by
  unfold vertexCoordinate
  erw [Functor.map_preimage, eval_coordinate]

/-- Changing coefficients commutes with the transport operators. -/
theorem vertexCoordinate_naturality (φ : F ⟶ G) {s t : SimplexCategoryᵒᵖ}
    (a : s ⟶ t) {x : (components.obj U.diagonal).obj s}
    {y : (components.obj U.diagonal).obj t} (h : (components.obj U.diagonal).map a x = y) :
    frameTransport U T e a x ≫ vertexCoordinate U T e d φ x =
      vertexCoordinate U T e d φ y ≫ frameTransport U T d a x := by
  apply T.map_injective
  let v : ConnectedComponents (U.diagonalOpen t).left := y
  apply (cancel_epi (e.eval (U.firstVertexMap t) v)).mp
  erw [T.map_comp, T.map_comp, eval_frameTransport_assoc U T e a h,
    eval_vertexCoordinate_assoc U T e d φ y, eval_vertexCoordinate U T e d φ x,
    eval_frameTransport U T d a h, φ.naturality_assoc]
  rfl

/-- The map of local systems induced by a map of trivialized presheaves. -/
def frameSystemMap (φ : F ⟶ G) : frameSystem U T e ⟶ frameSystem U T d :=
  ObjectProperty.homMk {
    app x := vertexCoordinate U T e d φ x.unop.val
    naturality _ _ f := vertexCoordinate_naturality U T e d φ f.unop.hom f.unop.map_val }

theorem frameSystemMap_id : frameSystemMap U T e e (𝟙 F) = 𝟙 (frameSystem U T e) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ ?_))
  change vertexCoordinate U T e e (𝟙 F) x.unop.val = 𝟙 A
  apply T.map_injective
  unfold vertexCoordinate
  erw [Functor.map_preimage, coordinate_id, T.map_id]

theorem frameSystemMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) :
    frameSystemMap U T e p (φ ≫ ψ) =
      frameSystemMap U T e d φ ≫ frameSystemMap U T d p ψ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ ?_))
  change vertexCoordinate U T e p (φ ≫ ψ) x.unop.val =
    vertexCoordinate U T e d φ x.unop.val ≫ vertexCoordinate U T d p ψ x.unop.val
  apply T.map_injective
  unfold vertexCoordinate
  rw [T.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
  exact e.coordinate_comp d p φ ψ _ _ _ _

/-- Isomorphic sheaves give isomorphic local systems, allowing arbitrary
choices of the two trivializations. -/
def frameSystemIso (φ : F ≅ G) : frameSystem U T e ≅ frameSystem U T d where
  hom := frameSystemMap U T e d φ.hom
  inv := frameSystemMap U T d e φ.inv
  hom_inv_id := by rw [← frameSystemMap_comp, φ.hom_inv_id, frameSystemMap_id]
  inv_hom_id := by rw [← frameSystemMap_comp, φ.inv_hom_id, frameSystemMap_id]

end EtaleHomotopy.EtaleFrame

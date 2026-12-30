/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameIndependent
public import Nyll.EtaleHomotopy.Comparison.MapDescent

/-!
# Full faithfulness of the local system of a framed sheaf

The maps defined on diagonal opens by a morphism of local systems
descend to a unique morphism of sheaves. In particular, the functor
on framed sheaves reflects isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful]
  {F G : Sheaf (etaleTopology X) C} {A B : D}
  (e : EtaleFrame F.obj U.vertexOpen (T.obj A)) (d : EtaleFrame G.obj U.vertexOpen (T.obj B))
  (τ : frameSystem U T e ⟶ frameSystem U T d)
  {s : SimplexCategoryᵒᵖ} {V : EtaleOpen X}

theorem existsUnique_mapOfSystem :
    ∃! f : F.obj ⟶ G.obj, ∀ (V : EtaleOpen X) (a : V ⟶ U.vertexOpen),
      f.app (op V) = localMap U T e d τ a := by
  refine U.existsUnique_map (fun _ a ↦ localMap U T e d τ a) ?_
  intro V W g a b
  rw [localMap_eq U T e d τ b (g ≫ a)]
  exact localMap_restrict U T e d τ g a

/-- Descend a morphism of local coefficient systems. -/
def mapOfSystem : F ⟶ G :=
  ⟨(existsUnique_mapOfSystem U T e d τ).choose⟩

theorem mapOfSystem_app (p : V ⟶ U.diagonalOpen s) :
    (mapOfSystem U T e d τ).hom.app (op V) = localMap U T e d τ p :=
  ((existsUnique_mapOfSystem U T e d τ).choose_spec.1 V (p ≫ U.firstVertexMap s)).trans
    (localMap_face U T e d τ p (PrincipalDescent.first s))

theorem localMap_frameSystemMap (f : F.obj ⟶ G.obj) (p : V ⟶ U.diagonalOpen s) :
    localMap U T e d (frameSystemMap U T e d f) p = f.app (op V) := by
  refine d.hom_ext (p ≫ U.firstVertexMap s) fun x ↦ ?_
  rw [localMap_eval]
  change e.eval _ _ ≫ T.map (vertexCoordinate U T e d f (schemeComponents.map p.left x)) = _
  unfold vertexCoordinate
  erw [Functor.map_preimage, ← e.coordinate_restrict, eval_coordinate]
  rfl

theorem mapOfSystem_frameSystemMap (f : F ⟶ G) :
    mapOfSystem U T e d (frameSystemMap U T e d f.hom) = f := by
  apply (sheafToPresheaf _ _).map_injective
  refine U.hom_ext_vertex (G := G) fun V a ↦ ?_
  exact (mapOfSystem_app U T e d _ a).trans (localMap_frameSystemMap U T e d f.hom a)

theorem frameSystemMap_mapOfSystem :
    frameSystemMap U T e d (mapOfSystem U T e d τ).hom = τ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ ?_))
  let s := x.unop.obj
  let y : ConnectedComponents (U.diagonalOpen s).left := x.unop.val
  let p := 𝟙 (U.diagonalOpen s)
  change vertexCoordinate U T e d (mapOfSystem U T e d τ).hom x.unop.val = τ.hom.app x
  apply T.map_injective
  apply (cancel_epi (e.eval (U.firstVertexMap s) y)).mp
  erw [eval_vertexCoordinate, mapOfSystem_app U T e d τ p]
  have h := localMap_eval U T e d τ p y
  unfold p at h
  erw [Category.id_comp, EtaleOpen.id_left, schemeComponents.map_id] at h
  exact h

/-- Morphisms of trivialized sheaves correspond bijectively to morphisms
of the associated local coefficient systems. -/
def frameSystemHomEquiv :
    (F ⟶ G) ≃ (frameSystem U T e ⟶ frameSystem U T d) where
  toFun f := frameSystemMap U T e d f.hom
  invFun := mapOfSystem U T e d
  left_inv := mapOfSystem_frameSystemMap U T e d
  right_inv := frameSystemMap_mapOfSystem U T e d

/-- An isomorphism of local systems identifies the original sheaves. -/
def isoOfFrameSystem (a : frameSystem U T e ≅ frameSystem U T d) : F ≅ G where
  hom := mapOfSystem U T e d a.hom
  inv := mapOfSystem U T d e a.inv
  hom_inv_id := by
    apply (frameSystemHomEquiv U T e e).injective
    change frameSystemMap U T e e (_ ≫ _) = frameSystemMap U T e e (𝟙 _)
    rw [frameSystemMap_comp U T e d e, frameSystemMap_mapOfSystem,
      frameSystemMap_mapOfSystem, a.hom_inv_id, frameSystemMap_id]
  inv_hom_id := by
    apply (frameSystemHomEquiv U T d d).injective
    change frameSystemMap U T d d (_ ≫ _) = frameSystemMap U T d d (𝟙 _)
    rw [frameSystemMap_comp U T d e d, frameSystemMap_mapOfSystem,
      frameSystemMap_mapOfSystem, a.inv_hom_id, frameSystemMap_id]

end EtaleHomotopy.EtaleFrame

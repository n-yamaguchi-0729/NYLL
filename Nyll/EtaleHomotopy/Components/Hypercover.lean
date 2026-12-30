/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Descent
public import Nyll.EtaleHomotopy.Hypercover.Edges

/-!
# Components of an étale hypercover

Friedlander, *Étale homotopy of simplicial schemes*, Proposition 5.2.
The comparison is an isomorphism already for the diagonal of each hypercover.
Only the scheme of vertices of the base needs to be locally noetherian.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)

/-- The diagonal is termwise étale over the base. -/
instance etale_augmentation (s : SimplexCategoryᵒᵖ) : Etale (U.augmentation.app s) :=
  (U.row s).etale _ trivial

/-- The diagonal is termwise surjective over the base. -/
instance surjective_augmentation (s : SimplexCategoryᵒᵖ) : Surjective (U.augmentation.app s) :=
  (U.row s).surjective_π _

private theorem diagonal_edge_face (i : Fin 2) :
    (U.map (SimplexCategory.σ (0 : Fin 1)).op).app 1 trivial ≫ U.diagonal.δ i =
      (U.row (op ⦋0⦌)).map (SimplexCategory.δ i) trivial trivial := by
  let a := SimplexCategory.σ (0 : Fin 1)
  let b := SimplexCategory.δ i
  change (U.map a.op).app 1 trivial ≫ (U.map b.op).app 1 trivial ≫
    (U.row (op ⦋0⦌)).map b trivial trivial = _
  rw [← Category.assoc, ← U.map_comp a.op b.op 1, ← op_comp,
    Subsingleton.elim (b ≫ a) (𝟙 ⦋0⦌), op_id, U.map_id, Category.id_comp]

/-- Points in the same fiber on vertices are joined by a diagonal edge.
Take a vertical edge in the zeroth row and apply the horizontal degeneracy. -/
theorem exists_diagonal_edge (x y : U.diagonal _⦋0⦌)
    (h : U.augmentation.app (op ⦋0⦌) x = U.augmentation.app (op ⦋0⦌) y) :
    ∃ z : U.diagonal _⦋1⦌, U.diagonal.δ (1 : Fin 2) z = x ∧ U.diagonal.δ (0 : Fin 2) z = y := by
  obtain ⟨z, hx, hy⟩ := (U.row (op ⦋0⦌)).exists_edge x y h
  refine ⟨(U.map (SimplexCategory.σ (0 : Fin 1)).op).app 1 trivial z, ?_, ?_⟩
  · exact (congrArg (fun f : (U.row (op ⦋0⦌)).obj 1 trivial ⟶ U.diagonal _⦋0⦌ => f z)
      (U.diagonal_edge_face 1)).trans hx
  · exact (congrArg (fun f : (U.row (op ⦋0⦌)).obj 1 trivial ⟶ U.diagonal _⦋0⦌ => f z)
      (U.diagonal_edge_face 0)).trans hy

variable [IsLocallyNoetherian (X _⦋0⦌)]

/-- The diagonal augmentation induces a bijection on connected components. -/
theorem bijective_mapπ₀_augmentation :
    Function.Bijective (SSet.mapπ₀ (components.map U.augmentation)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (U.augmentation.app (op ⦋0⦌))
  apply bijective_mapπ₀_of_lift_edges U.augmentation (U.augmentation.app (op ⦋0⦌)).isOpenMap
  intro x y h
  obtain ⟨z, rfl, rfl⟩ := U.exists_diagonal_edge x y h
  exact componentOfVertex_edge U.diagonal z

instance isIso_mapπ₀_augmentation : IsIso (SSet.π₀Functor.map (components.map U.augmentation)) :=
  (CategoryTheory.isIso_iff_bijective _).mpr U.bijective_mapπ₀_augmentation

/-- The canonical comparison of components of the diagonal with those of the base. -/
def π₀Iso : (components.obj U.diagonal).π₀ ≅ (components.obj X).π₀ :=
  @asIso _ _ _ _ (SSet.π₀Functor.map (components.map U.augmentation)) U.isIso_mapπ₀_augmentation

/-- On vertices the component comparison is induced by the augmentation. -/
@[simp]
theorem π₀Iso_hom_vertex (x : U.diagonal _⦋0⦌) :
    U.π₀Iso.hom (componentOfVertex U.diagonal x) =
      componentOfVertex X (U.augmentation.app (op ⦋0⦌) x) := rfl

variable {U} [IsLocallyNoetherian (Y _⦋0⦌)] {V : SimplicialHypercover Y} {f : X ⟶ Y}

/-- Compatibility with maps of hypercovers over arbitrary base maps. -/
@[reassoc]
theorem Hom.π₀Iso_naturality (φ : U.Hom V f) :
    SSet.π₀Functor.map (components.map φ.diagonal) ≫ V.π₀Iso.hom =
      U.π₀Iso.hom ≫ SSet.π₀Functor.map (components.map f) := by
  change (components ⋙ SSet.π₀Functor).map φ.diagonal ≫
    (components ⋙ SSet.π₀Functor).map V.augmentation =
      (components ⋙ SSet.π₀Functor).map U.augmentation ≫ (components ⋙ SSet.π₀Functor).map f
  rw [← Functor.map_comp, ← Functor.map_comp, φ.diagonal_augmentation]

end SimplicialHypercover

end EtaleHomotopy

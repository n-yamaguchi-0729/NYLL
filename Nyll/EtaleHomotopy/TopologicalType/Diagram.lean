/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.TopologicalType.Base
public import Nyll.EtaleHomotopy.Hypercover.BaseChange
public import Nyll.EtaleHomotopy.Components.Basic

/-!
# The diagrams of diagonals and of connected components

At a rigid hypercover the étale topological type is the simplicial set of
connected components of its diagonal, as in Friedlander, Definition 4.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X Y Z : P.Base}

/-- The underlying ordinary hypercover. -/
def ordinary (X : P.Base) (U : HRR P X.obj) : SimplicialHypercover X.obj :=
  U.toSimplicialRigidHypercover.toHypercover (PointFamily.covers_levels X)

variable {U U' : HRR P X.obj} {V V' : HRR P Y.obj} {W : HRR P Z.obj}
  {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}

/-- A morphism of diagonal simplicial schemes. -/
def diagonalMap (φ : U.OverHom V f) : (ordinary X U).diagonal ⟶ (ordinary Y V).diagonal :=
  (φ.toHypercover (PointFamily.covers_levels X) (PointFamily.covers_levels Y)).diagonal

@[reassoc]
theorem diagonalMap_augmentation (φ : U.OverHom V f) :
    diagonalMap φ ≫ (ordinary Y V).augmentation = (ordinary X U).augmentation ≫ f :=
  SimplicialHypercover.Hom.diagonal_augmentation _

theorem diagonalMap_comp (φ : U.OverHom V f) (ψ : V.OverHom W g) :
    diagonalMap (φ.comp ψ) = diagonalMap φ ≫ diagonalMap ψ := rfl

/-- The diagram of diagonal simplicial schemes. -/
def diagonals (X : P.Base) : HRR P X.obj ⥤ SimplicialObject Scheme.{u} where
  obj U := (ordinary X U).diagonal
  map i := diagonalMap (overId i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The canonical compatible augmentations of all diagonals. -/
def augmentations (X : P.Base) : diagonals X ⟶ (Functor.const _).obj X.obj where
  app U := (ordinary X U).augmentation
  naturality _ _ i := diagonalMap_augmentation (overId i)

/-- The cofiltered diagram of simplicial sets in the definition of the topological type. -/
def diagram (X : P.Base) : HRR P X.obj ⥤ SSet.{u} := diagonals X ⋙ components

/-- The simplices in a specified degree of a specified stage. -/
theorem diagram_obj_obj (X : P.Base) (U : HRR P X.obj) (n : ℕ) :
    ((diagram X).obj U).obj (op ⦋n⦌) =
      ConnectedComponents ((U.row (op ⦋n⦌)).obj n trivial) := rfl

/-- The map of simplicial sets attached to a map of hypercovers over a base morphism. -/
def stageMap (φ : U.OverHom V f) : (diagram X).obj U ⟶ (diagram Y).obj V :=
  components.map (diagonalMap φ)

theorem stageMap_comp (φ : U.OverHom V f) (ψ : V.OverHom W g) :
    stageMap (φ.comp ψ) = stageMap φ ≫ stageMap ψ :=
  components.map_comp (diagonalMap φ) (diagonalMap ψ)

theorem stageMap_changeBase (φ : U.OverHom V f) {f' : X.obj ⟶ Y.obj} (e : f = f') :
    stageMap (φ.changeBase e) = stageMap φ := rfl

theorem stageMap_precomp (i : U' ⟶ U) (φ : U.OverHom V f) :
    stageMap (precomp i φ) = (diagram X).map i ≫ stageMap φ :=
  components.map_comp (diagonalMap (overId i)) (diagonalMap φ)

theorem stageMap_postcomp (φ : U.OverHom V f) (i : V ⟶ V') :
    stageMap (postcomp φ i) = stageMap φ ≫ (diagram Y).map i :=
  components.map_comp (diagonalMap φ) (diagonalMap (overId i))

/-- Every square over the same morphism of the bases commutes on the diagonal. -/
@[reassoc]
theorem stageMap_naturality (φ : U.OverHom V f) (ψ : U'.OverHom V' f)
    (i : U ⟶ U') (j : V ⟶ V') :
    (diagram X).map i ≫ stageMap ψ = stageMap φ ≫ (diagram Y).map j := by
  rw [← stageMap_precomp, ← stageMap_postcomp, Subsingleton.elim (precomp i ψ) (postcomp φ j)]

end HRR

end EtaleHomotopy

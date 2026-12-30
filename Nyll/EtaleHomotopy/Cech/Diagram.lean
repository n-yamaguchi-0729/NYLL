/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.BaseChange
public import Nyll.EtaleHomotopy.Cech.Diagonal
public import Nyll.EtaleHomotopy.TopologicalType.Diagram

/-!
# The Čech diagram of a simplicial scheme

At a rigid covering the stage is the simplicial set of connected components
of the diagonal of the ordinary Čech nerve. In degree `n` the scheme in this
formula is a fibre product with `n + 1` factors.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RC

open SimplicialHypercover

variable {P : PointFamily.{u}} {X Y Z : P.Base}

instance (V : RC P X.obj) (s : SimplexCategoryᵒᵖ) : Surjective (V.π.app s) :=
  (V.cover s).surjective (PointFamily.covers_levels X s)

/-- The ordinary Čech hypercover of a rigid simplicial covering. -/
def nerve (X : P.Base) (U : RC P X.obj) : SimplicialHypercover X.obj := cech U.π

variable {U U' : RC P X.obj} {V V' : RC P Y.obj} {W : RC P Z.obj}
  {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}

/-- The simplicial morphism of Čech diagonals induced by a rigid map. -/
def diagonalMap (φ : U.OverHom V f) : (nerve X U).diagonal ⟶ (nerve Y V).diagonal :=
  (cechMap V.π U.π φ.totalMap f φ.comm).diagonal

@[reassoc]
theorem diagonalMap_augmentation (φ : U.OverHom V f) :
    diagonalMap φ ≫ (nerve Y V).augmentation = (nerve X U).augmentation ≫ f :=
  Hom.diagonal_augmentation (cechMap V.π U.π φ.totalMap f φ.comm)

theorem diagonalMap_id (U : RC P X.obj) : diagonalMap U.id = 𝟙 (nerve X U).diagonal :=
  cechMap_diagonal_id U.π U.id.comm

theorem diagonalMap_comp (φ : U.OverHom V f) (ψ : V.OverHom W g) :
    diagonalMap (φ.comp ψ) = diagonalMap φ ≫ diagonalMap ψ :=
  cechMap_diagonal_comp W.π V.π U.π φ.totalMap f φ.comm ψ.totalMap g ψ.comm (φ.comp ψ).comm

theorem diagonalMap_changeBase (φ : U.OverHom V f) {f' : X.obj ⟶ Y.obj} (e : f = f') :
    diagonalMap (φ.changeBase e) = diagonalMap φ := by
  subst f'
  rfl

/-- The diagram of diagonal simplicial schemes on rigid coverings. -/
def diagonals (X : P.Base) : RC P X.obj ⥤ SimplicialObject Scheme.{u} where
  obj U := (nerve X U).diagonal
  map i := diagonalMap (overId i)
  map_id U := diagonalMap_id U
  map_comp i j := by
    exact (diagonalMap_changeBase (X := X) (Y := X) ((overId i).comp (overId j))
      (Category.id_comp _)).trans (diagonalMap_comp (overId i) (overId j))

/-- The compatible augmentations of all Čech diagonals. -/
def augmentations (X : P.Base) : diagonals X ⟶ (Functor.const _).obj X.obj where
  app U := (nerve X U).augmentation
  naturality _ _ i := diagonalMap_augmentation (overId i)

/-- The simplicial sets in the Čech topological type of Friedlander, Definition 4.4. -/
def diagram (X : P.Base) : RC P X.obj ⥤ SSet.{u} := diagonals X ⋙ components

/-- The scheme underlying the simplices of one Čech stage. -/
theorem diagram_obj_obj (X : P.Base) (U : RC P X.obj) (n : ℕ) :
    ((diagram X).obj U).obj (op ⦋n⦌) =
      ConnectedComponents (↥(widePullback (X.obj _⦋n⦌)
        (fun _ : Fin (n + 1) => U.total _⦋n⦌) (fun _ => U.π.app (op ⦋n⦌)))) := rfl

/-- A map of stages over an arbitrary map of base schemes. -/
def stageMap (φ : U.OverHom V f) : (diagram X).obj U ⟶ (diagram Y).obj V :=
  components.map (diagonalMap φ)

theorem stageMap_id (U : RC P X.obj) : stageMap U.id = 𝟙 ((diagram X).obj U) := by
  rw [stageMap, diagonalMap_id]
  exact components.map_id _

theorem stageMap_comp (φ : U.OverHom V f) (ψ : V.OverHom W g) :
    stageMap (φ.comp ψ) = stageMap φ ≫ stageMap ψ := by
  rw [stageMap, diagonalMap_comp]
  exact components.map_comp (diagonalMap φ) (diagonalMap ψ)

theorem stageMap_changeBase (φ : U.OverHom V f) {f' : X.obj ⟶ Y.obj} (e : f = f') :
    stageMap (φ.changeBase e) = stageMap φ :=
  congrArg components.map (diagonalMap_changeBase φ e)

theorem stageMap_precomp (i : U' ⟶ U) (φ : U.OverHom V f) :
    stageMap (precomp i φ) = (diagram X).map i ≫ stageMap φ := by
  rw [precomp, stageMap_changeBase, stageMap_comp]
  rfl

theorem stageMap_postcomp (φ : U.OverHom V f) (i : V ⟶ V') :
    stageMap (postcomp φ i) = stageMap φ ≫ (diagram Y).map i := by
  rw [postcomp, stageMap_changeBase, stageMap_comp]
  rfl

/-- Rigidity makes stage maps natural in every refinement. -/
@[reassoc]
theorem stageMap_naturality (φ : U.OverHom V f) (ψ : U'.OverHom V' f)
    (i : U ⟶ U') (j : V ⟶ V') :
    (diagram X).map i ≫ stageMap ψ = stageMap φ ≫ (diagram Y).map j := by
  rw [← stageMap_precomp, ← stageMap_postcomp, Subsingleton.elim (precomp i ψ) (postcomp φ j)]

end RC

end EtaleHomotopy

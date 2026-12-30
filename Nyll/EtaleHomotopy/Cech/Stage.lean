/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Diagram

/-!
# The map from a rigid hypercover to a Čech nerve

Every map on vertices gives a map to the Čech nerve of the target covering.
It is natural for maps of rigid hypercovers in the source and maps of
coverings in the target, even when the underlying simplicial schemes vary.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

open SimplicialHypercover

variable {P : PointFamily.{u}} {X Y Z : P.Base}
  {U U' : HRR P X.obj} {V : HRR P Y.obj} {A A' : RC P Y.obj} {B : RC P Z.obj}
  {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}

/-- Extend a rigid map on vertices to an ordinary morphism into the Čech hypercover. -/
def toCechHom (φ : U.vertices.OverHom A f) : (ordinary X U).Hom (RC.nerve Y A) f :=
  toCech (U := ordinary X U) (f := f) A.π φ.totalMap φ.comm

/-- The diagonal morphism determined by a map on vertices. -/
def toCechDiagonal (φ : U.vertices.OverHom A f) :
    (ordinary X U).diagonal ⟶ (RC.nerve Y A).diagonal :=
  (toCechHom φ).diagonal

@[reassoc]
theorem toCechDiagonal_augmentation (φ : U.vertices.OverHom A f) :
    toCechDiagonal φ ≫ (RC.nerve Y A).augmentation = (ordinary X U).augmentation ≫ f :=
  (toCechHom φ).diagonal_augmentation

/-- The maps on diagonals commute with precomposition by rigid morphisms. -/
theorem toCechDiagonal_pre (φ : U.OverHom V f) (ψ : V.vertices.OverHom B g) :
    toCechDiagonal ((verticesMap φ).comp ψ) = diagonalMap φ ≫ toCechDiagonal ψ :=
  toCech_diagonal_precomp (U := ordinary X U) (V := ordinary Y V) B.π
    (φ.toHypercover (PointFamily.covers_levels X) (PointFamily.covers_levels Y)) g
    ψ.totalMap ψ.comm ((verticesMap φ).comp ψ).comm

/-- The maps on diagonals commute with postcomposition by maps of coverings. -/
theorem toCechDiagonal_post (φ : U.vertices.OverHom A f) (ψ : A.OverHom B g) :
    toCechDiagonal (φ.comp ψ) = toCechDiagonal φ ≫ RC.diagonalMap ψ :=
  toCech_diagonal_postcomp (U := ordinary X U) (f := f) B.π A.π
    φ.totalMap φ.comm ψ.totalMap g ψ.comm (φ.comp ψ).comm

/-- The comparison of simplicial sets at two specified stages. -/
def toCechStage (φ : U.vertices.OverHom A f) :
    (diagram X).obj U ⟶ (RC.diagram Y).obj A :=
  components.map (toCechDiagonal φ)

theorem toCechStage_pre (φ : U.OverHom V f) (ψ : V.vertices.OverHom B g) :
    toCechStage ((verticesMap φ).comp ψ) = stageMap φ ≫ toCechStage ψ := by
  rw [toCechStage, toCechDiagonal_pre]
  exact components.map_comp _ _

theorem toCechStage_post (φ : U.vertices.OverHom A f) (ψ : A.OverHom B g) :
    toCechStage (φ.comp ψ) = toCechStage φ ≫ RC.stageMap ψ := by
  rw [toCechStage, toCechDiagonal_post]
  exact components.map_comp _ _

theorem toCechStage_changeBase (φ : U.vertices.OverHom A f)
    {f' : X.obj ⟶ Y.obj} (e : f = f') :
    toCechStage (φ.changeBase e) = toCechStage φ := by
  subst f'
  rfl

/-- For a fixed base map, all squares formed by refinements commute. -/
theorem toCechStage_naturality (φ : U.vertices.OverHom A f) (ψ : U'.vertices.OverHom A' f)
    (i : U ⟶ U') (j : A ⟶ A') :
    (diagram X).map i ≫ toCechStage ψ = toCechStage φ ≫ (RC.diagram Y).map j := by
  let l := (verticesMap (overId i)).comp ψ
  let r := φ.comp (RC.overId j)
  have eq : l.changeBase (Category.id_comp _) = r.changeBase (Category.comp_id _) :=
    Subsingleton.elim _ _
  change stageMap (overId i) ≫ toCechStage ψ = toCechStage φ ≫ RC.stageMap (RC.overId j)
  rw [← toCechStage_pre, ← toCechStage_post]
  exact (toCechStage_changeBase l (Category.id_comp _)).symm.trans
    ((congrArg (fun a : U.vertices.OverHom A' f => toCechStage a) eq).trans
      (toCechStage_changeBase r (Category.comp_id _)))

/-- Over a common index of rigid hypercovers the comparison is the canonical
map to the Čech nerve of each vertex covering. -/
def toCechStages (X : P.Base) : diagram X ⟶ vertexFunctor P X.obj ⋙ RC.diagram X where
  app U := toCechStage U.vertices.id
  naturality U V i := toCechStage_naturality U.vertices.id V.vertices.id i
    ((vertexFunctor P X.obj).map i)

end HRR

end EtaleHomotopy

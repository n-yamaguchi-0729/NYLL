/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.TopologicalType.Functor
public import Nyll.EtaleHomotopy.TopologicalType.Faithful
public import Nyll.EtaleHomotopy.Hypercover.Vertices
public import Nyll.EtaleHomotopy.Pro.Simplicial.Pointed

/-!
# The pointed étale topological type

Friedlander, *Étale Homotopy of Simplicial Schemes*, p. 37. A geometric
point of degree zero specifies a compatible choice of vertex at every stage.
We form a genuine pro-object in pointed simplicial sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Pointed simplicial schemes with a fixed test field for the geometric point. -/
abbrev PointedBase (P : PointFamily.{u}) (i : P.ι) :=
  StructuredArrow (P.spec i)
    (P.forgetBase ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ Scheme).obj (op ⦋0⦌))

namespace PointedBase

variable {P : PointFamily.{u}} {i : P.ι} {X Y Z : PointedBase P i}

/-- Forget the geometric point. -/
def forget (P : PointFamily.{u}) (i : P.ι) : PointedBase P i ⥤ P.Base :=
  StructuredArrow.proj _ _

/-- The marked lift in hypercover degree zero of the zeroth row. -/
def lift (X : PointedBase P i) (U : HRR P X.right.obj) :
    P.spec i ⟶ (HRR.ordinary X.right U).diagonal _⦋0⦌ :=
  (U.row (op ⦋0⦌)).vertex trivial X.hom

/-- The lift over the chosen point projects to that point. -/
@[reassoc (attr := simp)]
theorem lift_augmentation (X : PointedBase P i) (U : HRR P X.right.obj) :
    lift X U ≫ (HRR.ordinary X.right U).augmentation.app (op ⦋0⦌) = X.hom :=
  (U.row (op ⦋0⦌)).vertex_π trivial X.hom

/-- The component of the marked vertex. -/
def vertex (X : PointedBase P i) (U : HRR P X.right.obj) :
    (HRR.diagram X.right).obj U _⦋0⦌ :=
  ConnectedComponents.mk (lift X U (P.pt i))

/-- The component of the base point is natural for all maps of rigid hypercovers
over a map of pointed schemes. -/
theorem map_vertex (f : X ⟶ Y) {U : HRR P X.right.obj} {V : HRR P Y.right.obj}
    (φ : U.OverHom V f.right.hom) :
    (HRR.stageMap (X := X.right) (Y := Y.right) φ).app (op ⦋0⦌) (vertex X U) = vertex Y V := by
  have e : X.hom ≫ f.right.hom.app (op ⦋0⦌) = Y.hom := StructuredArrow.w f
  have q : lift X U ≫ (HRR.diagonalMap φ).app (op ⦋0⦌) = lift Y V :=
    ((φ.app (op ⦋0⦌)).vertex_app trivial X.hom).trans
      (congrArg ((V.row (op ⦋0⦌)).vertex trivial) e)
  exact congrArg (fun a : P.spec i ⟶ (HRR.ordinary Y.right V).diagonal _⦋0⦌ =>
    ConnectedComponents.mk (a (P.pt i))) q

/-- A stage of the pointed topological type. -/
def stage (X : PointedBase P i) (U : HRR P X.right.obj) : PointedSSet.{u} :=
  Under.mk (SSet.const (vertex X U))

/-- A map of pointed stages. -/
def stageMap (f : X ⟶ Y) {U : HRR P X.right.obj} {V : HRR P Y.right.obj}
    (φ : U.OverHom V f.right.hom) : stage X U ⟶ stage Y V :=
  Under.homMk (HRR.stageMap (X := X.right) (Y := Y.right) φ)
    ((SSet.const_comp _ _).trans (congrArg SSet.const (map_vertex f φ)))

/-- Pointed inverse system. -/
def diagram (X : PointedBase P i) : HRR P X.right.obj ⥤ PointedSSet.{u} where
  obj := stage X
  map a := stageMap (𝟙 X) (HRR.overId a)
  map_id U := Under.UnderMorphism.ext ((HRR.diagram X.right).map_id U)
  map_comp a b := Under.UnderMorphism.ext ((HRR.diagram X.right).map_comp a b)

/-- The pointed type is indexed by the same rigid hypercovers. -/
def etaleType (X : PointedBase P i) : Pro.{u + 1, u + 1} PointedSSet.{u} :=
  Pro.of (diagram X)

/-- Rigid pullback yields the strict representative on pointed types. -/
def strictMap (f : X ⟶ Y) : Pro.Strict (etaleType X) (etaleType Y) where
  index := HRR.baseChange P f.right.hom
  map :=
    { app := fun V => stageMap f (HRR.pullMap f.right.hom V)
      naturality := fun _ _ a =>
        Under.UnderMorphism.ext ((etaleTypeStrictMap f.right).map.naturality a) }

/-- Map on pointed types. -/
def etaleTypeMap (f : X ⟶ Y) : etaleType X ⟶ etaleType Y :=
  (strictMap f).toHom

/-- The forgetful functor on pointed pro-simplicial sets. -/
def forgetPoints : Pro.{u + 1, u + 1} PointedSSet.{u} ⥤ ProSSet.{u} :=
  Pro.map (Under.forget _)

instance : forgetPoints.{u}.Faithful :=
  inferInstanceAs (Pro.map.{u + 1, u + 1} (Under.forget (SSet.stdSimplex.{u}.obj ⦋0⦌))).Faithful

@[simp]
theorem forgetPoints_obj (X : PointedBase P i) :
    forgetPoints.obj (etaleType X) = EtaleHomotopy.etaleType X.right := rfl

theorem forgetPoints_map (f : X ⟶ Y) :
    forgetPoints.map (etaleTypeMap f) = EtaleHomotopy.etaleTypeMap f.right := rfl

@[simp]
theorem etaleTypeMap_id (X : PointedBase P i) : etaleTypeMap (𝟙 X) = 𝟙 (etaleType X) := by
  apply forgetPoints.map_injective
  rw [forgetPoints_map, forgetPoints.map_id]
  exact EtaleHomotopy.etaleTypeMap_id X.right

theorem etaleTypeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleTypeMap (f ≫ g) = etaleTypeMap f ≫ etaleTypeMap g := by
  apply forgetPoints.map_injective
  rw [forgetPoints_map, forgetPoints.map_comp, forgetPoints_map, forgetPoints_map]
  exact EtaleHomotopy.etaleTypeMap_comp f.right g.right

/-- The pointed version of the étale topological type functor. -/
def pointedEtaleTopologicalType (P : PointFamily.{u}) (i : P.ι) :
    PointedBase P i ⥤ Pro.{u + 1, u + 1} PointedSSet.{u} where
  obj := etaleType
  map := etaleTypeMap
  map_id := etaleTypeMap_id
  map_comp := etaleTypeMap_comp

/-- Forgetting points gives the original functor, including its action on morphisms. -/
theorem forget_points (P : PointFamily.{u}) (i : P.ι) :
    pointedEtaleTopologicalType P i ⋙ forgetPoints = forget P i ⋙ etaleTopologicalType P :=
  rfl

end PointedBase

end EtaleHomotopy

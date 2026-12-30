/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Hypercover
public import Nyll.EtaleHomotopy.Hypercover.HomotopyCategory
public import Nyll.EtaleHomotopy.Hypercover.Index
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Nyll.EtaleHomotopy.Pro.Simplicial.Pointed

/-!
# Pointed hypercovers

Fix a map into the vertices of a simplicial scheme. A pointed
hypercover includes a lift of this map to its diagonal vertices.
Evaluating the lift at a point of the test scheme makes the simplicial
set of components of the diagonal into a pointed simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A hypercover of a simplicial scheme with a lift of the base point. -/
structure PointedHypercover {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
    (x : T ⟶ X _⦋0⦌) where
  /-- The underlying hypercover. -/
  cover : SimplicialHypercover X
  /-- The chosen lift to the scheme of diagonal vertices. -/
  lift : T ⟶ cover.diagonal _⦋0⦌
  /-- The lift lies over the specified base point. -/
  over : lift ≫ cover.augmentation.app (op ⦋0⦌) = x

namespace PointedHypercover

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}

instance (x : T ⟶ X _⦋0⦌) : SmallCategory (PointedHypercover x) where
  Hom U V := {φ : U.cover ⟶ V.cover // U.lift ≫ φ.down.diagonal.app (op ⦋0⦌) = V.lift}
  id U := ⟨𝟙 U.cover, Category.comp_id _⟩
  comp {U V W} φ ψ := ⟨φ.val ≫ ψ.val, by
    change U.lift ≫ φ.val.down.diagonal.app (op ⦋0⦌) ≫ ψ.val.down.diagonal.app (op ⦋0⦌) = W.lift
    rw [← Category.assoc, φ.property, ψ.property]⟩
  id_comp φ := Subtype.ext (Category.id_comp φ.val)
  comp_id φ := Subtype.ext (Category.comp_id φ.val)
  assoc φ ψ χ := Subtype.ext (Category.assoc φ.val ψ.val χ.val)

variable (x) in
/-- Forget the marked lift, retaining the hypercover. -/
def forget : PointedHypercover x ⥤ SimplicialHypercover X where
  obj U := U.cover
  map φ := φ.val

variable (t : T) (U : PointedHypercover x)

/-- The base vertex of the diagonal simplicial set of components. -/
def vertex : components.obj U.cover.diagonal _⦋0⦌ :=
  ConnectedComponents.mk (U.lift t)

/-- The pointed simplicial set given by a hypercover diagonal. -/
def stage : PointedSSet.{u} := Under.mk (SSet.const (U.vertex t))

/-- The vertex of this pointed simplicial set is the marked component. -/
theorem baseVertex_stage : baseVertex (U.stage t) = U.vertex t :=
  SSet.yonedaEquiv_const _

/-- Connectedness passes from the base to the diagonal. -/
theorem preconnected [LocallyNoetherianLevels X] [(components.obj X).IsPreconnected] :
    (components.obj U.cover.diagonal).IsPreconnected := by
  have := LocallyNoetherianLevels.level (X := X) (op ⦋0⦌)
  exact ⟨fun a b ↦ U.cover.bijective_mapπ₀_augmentation.injective (Subsingleton.elim _ _)⟩

variable {U} {V : PointedHypercover x}

/-- A pointed morphism acts on the connected components of the diagonal. -/
def stageMap (φ : U ⟶ V) : U.stage t ⟶ V.stage t :=
  Under.homMk (components.map φ.val.down.diagonal)
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      (congrArg (fun p : T ⟶ V.cover.diagonal _⦋0⦌ ↦ ConnectedComponents.mk (p t)) φ.property)))

variable (x) in
/-- The pointed simplicial set of diagonal components, functorially in pointed hypercovers. -/
def stages : PointedHypercover x ⥤ PointedSSet.{u} where
  obj U := U.stage t
  map φ := stageMap t φ
  map_id U := Under.UnderMorphism.ext (components.map_id U.cover.diagonal)
  map_comp φ ψ :=
    Under.UnderMorphism.ext (components.map_comp φ.val.down.diagonal ψ.val.down.diagonal)

end PointedHypercover

end EtaleHomotopy

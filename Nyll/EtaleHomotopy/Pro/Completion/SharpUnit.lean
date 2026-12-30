/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.TowerFundamentalGroup

/-!
# The comparison from a pointed homotopy type to its coskeleton tower

The maps into the derived tower are defined on pointed simplicial sets
by the two units, for singular realization and for coskeleton. Descent
through localization gives an actual cone on the homotopy category,
and then a natural map to the sharp functor on pro-objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy.Coskeleton

/-- Based map to the singular complex of the realization. -/
def singularUnit : 𝟭 PointedSSet.{u} ⟶ singularRealization :=
  PointedSSet.toWithUnit sSetTopAdj.unit

/-- A cone before localization. -/
def derivedCone : Functor.const ℕᵒᵖ ⟶ derived.{u} :=
  Functor.whiskerRight singularUnit (Functor.const _) ≫
    Functor.whiskerLeft singularRealization unitCone

/-- The canonical map into a stage of the derived coskeleton tower. -/
def toDerived (X : PointedSSet.{u}) (k : ℕᵒᵖ) : X ⟶ (derived.obj X).obj k :=
  (derivedCone.app X).app k

theorem toDerived_eq (X : PointedSSet.{u}) (k : ℕᵒᵖ) :
    toDerived X k = singularUnit.app X ≫ (pointedUnit (k.unop + 1)).app
      (singularRealization.obj X) := rfl

@[reassoc]
theorem toDerived_naturality {X Y : PointedSSet.{u}} (f : X ⟶ Y) (k : ℕᵒᵖ) :
    f ≫ toDerived Y k = toDerived X k ≫ (derived.map f).app k :=
  NatTrans.congr_app (derivedCone.naturality f) k

/-- The cone of homotopy types on a pointed simplicial set. -/
def derivedTypesCone : pointedHomotopyType.{u} ⋙ Functor.const ℕᵒᵖ ⟶ derivedTypes where
  app X :=
    { app k := pointedHomotopyType.map (toDerived X k)
      naturality := by
        intro i j a
        have h := (derivedCone.app X).naturality a
        change 𝟙 X ≫ toDerived X j = toDerived X i ≫ (derived.obj X).map a at h
        rw [Category.id_comp] at h
        exact (Category.id_comp _).trans ((congrArg pointedHomotopyType.map h).trans
          (pointedHomotopyType.map_comp _ _)) }
  naturality _ _ f := NatTrans.ext (funext fun k ↦
    (pointedHomotopyType.map_comp f (toDerived _ k)).symm.trans
      ((congrArg pointedHomotopyType.map (toDerived_naturality f k)).trans
        (pointedHomotopyType.map_comp _ _)))

local instance : Localization.Lifting pointedHomotopyType.{u} pointedWeakEquivalences
    derivedTypes onHomotopy := ⟨onHomotopyIso⟩

/-- The comparison cone on the pointed homotopy category. -/
def homotopyCone : Functor.const ℕᵒᵖ ⟶ onHomotopy.{u} :=
  Localization.liftNatTrans pointedHomotopyType pointedWeakEquivalences
    (pointedHomotopyType ⋙ Functor.const _) derivedTypes (Functor.const _) onHomotopy
    derivedTypesCone

/-- Its component on a concrete simplicial set is induced by the two units. -/
theorem homotopyCone_app (X : PointedSSet.{u}) (k : ℕᵒᵖ) :
    (homotopyCone.app (pointedHomotopyType.obj X)).app k =
      pointedHomotopyType.map (toDerived X k) ≫ (onHomotopyIso.inv.app X).app k := by
  unfold homotopyCone
  rw [Localization.liftNatTrans_app, NatTrans.comp_app, NatTrans.comp_app]
  exact Category.id_comp _

/-- The natural comparison to the sharp functor of Friedlander, Definition 6.1. -/
def sharpUnit : 𝟭 (Pro.{w, t} HoPointedSSet.{u}) ⟶ sharp :=
  (eqToIso Pro.map_id).inv ≫ Pro.Tower.coneMap (H := 𝟭 _) homotopyCone

end EtaleHomotopy.Coskeleton

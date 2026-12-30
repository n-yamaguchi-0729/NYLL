/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Homotopy
public import Nyll.EtaleHomotopy.Pro.Completion.Pointed

/-!
# The derived coskeleton tower on pointed homotopy types

A simplicial set need not be a Kan complex. To obtain a tower invariant
under weak equivalences we take the ordinary positive coskeleta of the
singular complex of the realization. A weak equivalence induces, at
every level, an actual homotopy equivalence on realizations. The whole
tower therefore descends through the pointed localization, with its
transition maps included.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.Coskeleton

/-- The singular complex of the realization, based via the adjunction unit. -/
def singularRealization : PointedSSet.{u} ⥤ PointedSSet.{u} :=
  PointedSSet.withUnit sSetTopAdj.unit

/-- The positive coskeleton tower of the singular complex of the realization. -/
def derived : PointedSSet.{u} ⥤ ℕᵒᵖ ⥤ PointedSSet.{u} :=
  singularRealization ⋙ pointedTower.flip

/-- On a pointed simplicial set the `k`th stage is the `(k + 1)`-coskeleton
of its singular realization. -/
theorem derived_obj (X : PointedSSet.{u}) (k : ℕ) :
    ((derived.obj X).obj (op k)).right =
      (SSet.cosk (k + 1)).obj (TopCat.toSSet.obj (SSet.toTop.obj X.right)) := rfl

/-- Each stage of the derived tower preserves pointed weak equivalences. -/
theorem derived_weakEquivalence {X Y : PointedSSet.{u}} {f : X ⟶ Y}
    (hf : pointedWeakEquivalences f) (k : ℕᵒᵖ) :
    pointedWeakEquivalences ((derived.map f).app k) :=
  weakEquivalence (k.unop + 1) (f := f.right) hf

/-- Pass to the pointed homotopy type at every stage. -/
def derivedTypes : PointedSSet.{u} ⥤ ℕᵒᵖ ⥤ HoPointedSSet.{u} :=
  derived ⋙ (Functor.whiskeringRight _ _ _).obj pointedHomotopyType

/-- The entire diagram of pointed homotopy types inverts weak equivalences. -/
theorem derivedTypes_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy derivedTypes := by
  intro X Y f hf
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun k ↦ isIso_pointedHomotopyType_map (derived_weakEquivalence hf k)

/-- The derived coskeleton tower as a functor on the pointed homotopy category. -/
def onHomotopy : HoPointedSSet.{u} ⥤ ℕᵒᵖ ⥤ HoPointedSSet.{u} :=
  Localization.lift derivedTypes derivedTypes_inverts pointedHomotopyType

/-- Localization recovers the concrete diagram, naturally including all transitions. -/
def onHomotopyIso : pointedHomotopyType.{u} ⋙ onHomotopy ≅ derivedTypes :=
  Localization.fac _ derivedTypes_inverts _

/-- The derived tower of a single pointed homotopy type as a pro-object. -/
def onHomotopyPro : HoPointedSSet.{u} ⥤ Pro.{0, 0} HoPointedSSet.{u} :=
  onHomotopy ⋙ Pro.ofFunctor _ _

end EtaleHomotopy.Coskeleton

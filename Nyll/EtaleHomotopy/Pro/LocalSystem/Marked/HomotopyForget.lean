/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyGroupMap

/-!
# Forgetting the class on a pointed homotopy type

The zero endomorphism on every coefficient group descends to a
natural operation on marked classes in the localized category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem.Homotopy

variable (M : AddCommGrpCat.{u}) (q : ℕ)

local instance : Localization.Lifting pointedHomotopyType.{u} pointedWeakEquivalences
    (markedCohomologyFunctor M q).rightOp (homotopyMarked M q) :=
  ⟨homotopyMarkedIso M q⟩

/-- Keep the marked system alone in the pointed homotopy category. -/
def erase : (homotopyMarked M q).leftOp ⟶ (homotopyMarked M q).leftOp :=
  (Localization.liftNatTrans pointedHomotopyType pointedWeakEquivalences
    (markedCohomologyFunctor M q).rightOp (markedCohomologyFunctor M q).rightOp
    (homotopyMarked M q) (homotopyMarked M q) (forgetValue M q).rightOp).leftOp

variable {M q} {X Y : PointedSSet.{u}} {T U V : HoPointedSSet.{u}}

/-- Action of a localized arrow on the set of all marked classes. -/
abbrev action (f : T ⟶ U) : Classes M q U ⟶ Classes M q T :=
  ((homotopyMarked M q).map f).unop

theorem action_id (x : Classes M q T) : action (𝟙 T) x = x := by
  unfold action
  rw [CategoryTheory.Functor.map_id, unop_id]
  rfl

theorem action_comp (f : T ⟶ U) (g : U ⟶ V) (x : Classes M q V) :
    action (f ≫ g) x = action f (action g x) := by
  unfold action
  rw [CategoryTheory.Functor.map_comp, unop_comp]
  rfl

theorem action_comparison (f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y)
    (x : MarkedCohomology M q Y) :
    action f ((comparison M q Y).hom x) = (comparison M q X).hom (pull f x) := by
  unfold pull
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Forgetting the class is compatible with the concrete description. -/
theorem erase_comparison (a : BasedClass M q X) :
    (erase M q).app (op (pointedHomotopyType.obj X)) ((comparison M q X).hom a.toClass) =
      (comparison M q X).hom (a.valueClass 0) := by
  let g := Localization.liftNatTrans pointedHomotopyType pointedWeakEquivalences
    (markedCohomologyFunctor M q).rightOp (markedCohomologyFunctor M q).rightOp
    (homotopyMarked M q) (homotopyMarked M q) (forgetValue M q).rightOp
  have he : g.app (pointedHomotopyType.obj X) ≫ (homotopyMarkedIso M q).hom.app X =
      (homotopyMarkedIso M q).hom.app X ≫ (forgetValue M q).rightOp.app X := by
    unfold g
    rw [Localization.liftNatTrans_app]
    change ((homotopyMarkedIso M q).hom.app X ≫ (forgetValue M q).rightOp.app X ≫
      (homotopyMarkedIso M q).inv.app X) ≫ _ = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop he) a.toClass

theorem erase_action (f : T ⟶ U) (x : Classes M q U) :
    (erase M q).app (op T) (action f x) = action f ((erase M q).app (op U) x) :=
  ConcreteCategory.congr_hom ((erase M q).naturality f.op) x

end EtaleHomotopy.LocalSystem.Homotopy

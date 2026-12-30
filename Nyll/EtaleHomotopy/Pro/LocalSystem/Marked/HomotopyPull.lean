/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.ForgetValue

/-!
# Pullback of marked classes along a morphism of pointed homotopy types

On a concrete model we transport the action of the localized functor back
to its original set of marked classes. The morphism may be any zigzag.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem.Homotopy

variable {M : AddCommGrpCat.{u}} {q : ℕ} {X Y Z : PointedSSet.{u}}

/-- Marked classes on a homotopy type. -/
abbrev Classes (M : AddCommGrpCat.{u}) (q : ℕ) (T : HoPointedSSet.{u}) :=
  ((homotopyMarked M q).obj T).unop

/-- The concrete description of marked classes on a simplicial model. -/
def comparison (M : AddCommGrpCat.{u}) (q : ℕ) (X : PointedSSet.{u}) :
    MarkedCohomology M q X ≅ Classes M q (pointedHomotopyType.obj X) :=
  ((homotopyMarkedIso M q).app X).unop

/-- Pullback through an arbitrary homotopy class between concrete models. -/
def pull (f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y) :
    MarkedCohomology M q Y ⟶ MarkedCohomology M q X :=
  (comparison M q Y).hom ≫ ((homotopyMarked M q).map f).unop ≫ (comparison M q X).inv

theorem pull_id :
    pull (M := M) (q := q) (𝟙 (pointedHomotopyType.obj X)) = 𝟙 _ := by
  unfold pull
  rw [CategoryTheory.Functor.map_id, unop_id, Category.id_comp, Iso.hom_inv_id]

theorem pull_comp (f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y)
    (g : pointedHomotopyType.obj Y ⟶ pointedHomotopyType.obj Z) :
    pull (M := M) (q := q) (f ≫ g) = pull g ≫ pull f := by
  unfold pull
  rw [CategoryTheory.Functor.map_comp, unop_comp, Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- A concrete simplicial map acts by ordinary pullback. -/
theorem pull_map (f : X ⟶ Y) (x : MarkedCohomology M q Y) :
    pull (pointedHomotopyType.map f) x = MarkedCohomology.pull f x := by
  have he : pull (M := M) (q := q) (pointedHomotopyType.map f) =
      (markedCohomologyFunctor M q).map f.op := by
    apply Quiver.Hom.op_inj
    change ((homotopyMarkedIso M q).inv.app X ≫
      (pointedHomotopyType ⋙ homotopyMarked M q).map f) ≫
      (homotopyMarkedIso M q).hom.app Y = (markedCohomologyFunctor M q).rightOp.map f
    rw [Category.assoc, NatTrans.naturality, Iso.inv_hom_id_app_assoc]
  rw [he]
  rfl

end EtaleHomotopy.LocalSystem.Homotopy

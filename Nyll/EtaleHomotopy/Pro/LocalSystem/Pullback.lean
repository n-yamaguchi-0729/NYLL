/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Change

/-!
# Pullback of cochains with local coefficients

A simplicial map induces a cosimplicial map from cochains on the
target to cochains with the pulled-back coefficients on the source.
The construction respects composition and change of coefficients.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] {m n : SimplexCategory} (L : LocalSystem Y A)

/-- Degreewise pullback of cochains. -/
noncomputable def pullSections (f : X ⟶ Y) (n : SimplexCategory) :
    L.sections n ⟶ (L.pullback f).sections n :=
  Pi.lift (fun x : X.obj (op n) ↦ L.eval (f.app _ x))

/-- Pullback evaluates on the image of a simplex. -/
@[reassoc]
theorem pullSections_eval (f : X ⟶ Y) (x : X.obj (op n)) :
    L.pullSections f n ≫ (L.pullback f).eval x = L.eval (f.app _ x) :=
  Pi.lift_comp_π _ _

/-- Pullback commutes with the action of all simplicial operators. -/
theorem pullSections_naturality (f : X ⟶ Y) (a : m ⟶ n) :
    L.sectionsMap a ≫ L.pullSections f n =
      L.pullSections f m ≫ (L.pullback f).sectionsMap a := by
  refine (L.pullback f).sections_ext fun y ↦ ?_
  have h : Y.map a.op (f.app _ y) = f.app _ (X.map a.op y) :=
    (f.naturality_apply a.op y).symm
  erw [Category.assoc, Category.assoc, pullSections_eval, L.sectionsMap_eval _ h,
    (L.pullback f).sectionsMap_eval a (y := y) rfl, pullSections_eval_assoc]
  rfl

/-- Pullback as a morphism of cosimplicial objects. -/
noncomputable def pull (f : X ⟶ Y) : L.cosimplicial ⟶ (L.pullback f).cosimplicial where
  app := L.pullSections f
  naturality {_ _} a := L.pullSections_naturality f a

/-- Pullback along the identity is the identity on cochains. -/
@[simp]
theorem pull_id : L.pull (𝟙 Y) = 𝟙 L.cosimplicial := by
  refine NatTrans.ext (funext fun n ↦ L.sections_ext fun x ↦ ?_)
  exact (L.pullSections_eval (𝟙 Y) x).trans (Category.id_comp _).symm

/-- Pullbacks on cochains compose contravariantly. -/
theorem pull_comp (L : LocalSystem Z A) (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.pull (f ≫ g) = L.pull g ≫ (L.pullback g).pull f := by
  refine NatTrans.ext (funext fun n ↦ (L.pullback (f ≫ g)).sections_ext fun x ↦ ?_)
  refine (L.pullSections_eval (f ≫ g) x).trans ?_
  change L.eval (g.app _ (f.app _ x)) = (L.pullSections g n ≫
    (L.pullback g).pullSections f n) ≫ ((L.pullback g).pullback f).eval x
  erw [Category.assoc, pullSections_eval, pullSections_eval]

/-- Pullback is natural with respect to maps of coefficient systems. -/
theorem pull_change {L M : LocalSystem Y A} (φ : L ⟶ M) (f : X ⟶ Y) :
    changeMap φ ≫ M.pull f = L.pull f ≫ changeMap ((pullbackFunctor A f).map φ) := by
  refine NatTrans.ext (funext fun n ↦ (M.pullback f).sections_ext fun x ↦ ?_)
  change (change φ n ≫ M.pullSections f n) ≫ (M.pullback f).eval x =
    (L.pullSections f n ≫ change ((pullbackFunctor A f).map φ) n) ≫ (M.pullback f).eval x
  erw [Category.assoc, Category.assoc, pullSections_eval, change_eval, change_eval,
    pullSections_eval_assoc]
  rfl

end EtaleHomotopy.LocalSystem

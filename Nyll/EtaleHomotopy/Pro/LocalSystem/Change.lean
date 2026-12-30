/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cosimplicial

/-!
# Changing the local coefficients of a cochain

A morphism of local systems acts on cochains by its map on each
coefficient fiber. Transport naturality makes this a morphism of
cosimplicial objects.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] {m n : SimplexCategory} {L M N : LocalSystem X A}

/-- The change of coefficients in each degree. -/
noncomputable def change (φ : L ⟶ M) (n : SimplexCategory) : L.sections n ⟶ M.sections n :=
  Limits.Pi.map (fun x : X.obj (op n) ↦ φ.hom.app (op (X.elementsMk _ x)))

/-- Changing local coefficients commutes with evaluation via the map on the fiber. -/
@[reassoc]
theorem change_eval (φ : L ⟶ M) (x : X.obj (op n)) :
    change φ n ≫ M.eval x = L.eval x ≫ φ.hom.app (op (X.elementsMk _ x)) :=
  Pi.map_π _ x

/-- Change of coefficients commutes with all cosimplicial operators. -/
theorem change_naturality (φ : L ⟶ M) (a : m ⟶ n) :
    L.sectionsMap a ≫ change φ n = change φ m ≫ M.sectionsMap a := by
  refine M.sections_ext fun y ↦ ?_
  erw [Category.assoc, Category.assoc, change_eval, M.sectionsMap_eval a (y := y) rfl,
    L.sectionsMap_eval_assoc a (y := y) rfl, change_eval_assoc, transport_naturality,
    Category.assoc]
  rfl

/-- Change of coefficients on cosimplicial cochains. -/
noncomputable def changeMap (φ : L ⟶ M) : L.cosimplicial ⟶ M.cosimplicial where
  app := change φ
  naturality {_ _} a := change_naturality φ a

/-- The cosimplicial cochain object is functorial in the coefficient system. -/
noncomputable def cosimplicialFunctor (X : SSet.{u}) (A : Type s) [Category.{v} A]
    [HasProducts.{u} A] : LocalSystem X A ⥤ CosimplicialObject A where
  obj L := L.cosimplicial
  map := changeMap
  map_id L := by
    refine NatTrans.ext (funext fun n ↦ L.sections_ext fun x ↦ ?_)
    change change (𝟙 L) n ≫ L.eval x = 𝟙 _ ≫ L.eval x
    rw [change_eval, Category.id_comp]
    exact Category.comp_id _
  map_comp {L M N} φ ψ := by
    refine NatTrans.ext (funext fun n ↦ N.sections_ext fun x ↦ ?_)
    change change (φ ≫ ψ) n ≫ N.eval x = (change φ n ≫ change ψ n) ≫ N.eval x
    erw [Category.assoc, change_eval, change_eval, change_eval_assoc, Category.assoc]
    rfl

end EtaleHomotopy.LocalSystem

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.Universal

/-!
# Continuous extension of natural transformations

A map of coefficient functors induces a natural map of their continuous
extensions. It is the unique transformation determined by the stagewise
coefficient maps.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, w} D] {F G H : Cᵒᵖ ⥤ D}

/-- Extension of a transformation by its components at constant systems. -/
noncomputable def extendNatTrans (α : F ⟶ G) : extend.{w, t} F ⟶ extend G :=
  extendDesc (α ≫ (constExtendIso G).hom)

/-- On a stage the extended transformation is the original coefficient map. -/
@[reassoc (attr := simp)]
theorem extendι_extendNatTrans (α : F ⟶ G) (X : Pro.{w, t} C) (i : X.I) :
    extendι F X i ≫ (extendNatTrans α).app (op X) =
      α.app (op (X.diagram.obj i)) ≫ extendι G X i := by
  refine (extendι_descApp (α ≫ (constExtendIso G).hom) X i).trans ?_
  erw [NatTrans.comp_app, Category.assoc, constExtendIso_hom_π]
  rfl

/-- Continuous extension preserves identity transformations. -/
@[simp]
theorem extendNatTrans_id : extendNatTrans.{w, t} (𝟙 F) = 𝟙 _ := by
  refine NatTrans.ext (funext fun X ↦ extend_hom_ext F X.unop fun i ↦ ?_)
  erw [extendι_extendNatTrans, NatTrans.id_app, NatTrans.id_app, Category.comp_id,
    Category.id_comp]

/-- Continuous extension preserves composition of transformations. -/
theorem extendNatTrans_comp (α : F ⟶ G) (β : G ⟶ H) :
    extendNatTrans.{w, t} (α ≫ β) = extendNatTrans α ≫ extendNatTrans β := by
  refine NatTrans.ext (funext fun X ↦ extend_hom_ext F X.unop fun i ↦ ?_)
  erw [NatTrans.comp_app, extendι_extendNatTrans, ← Category.assoc (extendι F X.unop i),
    extendι_extendNatTrans, Category.assoc _ (extendι G X.unop i),
    extendι_extendNatTrans, NatTrans.comp_app,
    Category.assoc]
  rfl

/-- Continuous extension as a functor of functor categories. -/
noncomputable def extendFunctor (C : Type u) [Category.{v} C] (D : Type u')
    [Category.{v'} D] [HasFilteredColimitsOfSize.{t, w} D] :
    (Cᵒᵖ ⥤ D) ⥤ (Pro.{w, t} C)ᵒᵖ ⥤ D where
  obj := extend
  map := extendNatTrans
  map_id _ := extendNatTrans_id
  map_comp α β := extendNatTrans_comp α β

end EtaleHomotopy.Pro

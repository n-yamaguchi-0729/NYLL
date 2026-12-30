/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.Functor
public import Nyll.EtaleHomotopy.Pro.Projection

/-!
# Continuous extension on constants

The extension agrees naturally with the original functor on constant
systems. Under this comparison the pullbacks along projections are
the structure maps of the filtered colimit.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, w} D] (F : Cᵒᵖ ⥤ D)

/-- The component on a constant inverse system of the natural comparison. -/
noncomputable def constExtendIsoApp (S : C) :
    F.obj (op S) ≅ extendObj F ((const.{w, t} C).obj S) := by
  let X := (const.{w, t} C).obj S
  let c : Cocone (X.diagram.op ⋙ F) :=
    { pt := F.obj (op S)
      ι :=
        { app := fun _ ↦ 𝟙 (F.obj (op S))
          naturality := fun {_ _} _ ↦ by
            change F.map (𝟙 (op S)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
            rw [F.map_id] } }
  refine ⟨extendι F X ConstIndex.mk, colimit.desc _ c, colimit.ι_desc c _, ?_⟩
  refine extend_hom_ext F X fun i ↦ ?_
  erw [← Category.assoc, Category.comp_id]
  exact (congrArg (fun f ↦ f ≫ extendι F X ConstIndex.mk)
    (colimit.ι_desc c (op i))).trans (Category.id_comp _)

/-- Natural identification of the original functor with the restriction
of its continuous extension to the constant pro-objects. -/
noncomputable def constExtendIso : F ≅ (const.{w, t} C).op ⋙ extend F :=
  NatIso.ofComponents (fun S ↦ constExtendIsoApp F S.unop) fun {_ _} f ↦
    (extendι_map F ((const C).map f.unop) ConstIndex.mk).symm

/-- The comparison carries pullback along a map to a constant object
to the pullback defined on its colimit class. -/
theorem constExtendIso_hom_map {X : Pro.{w, t} C} {S : C} (f : X ⟶ (const C).obj S) :
    (constExtendIso F).hom.app (op S) ≫ (extend F).map f.op =
      extendClass F X (toConstEquiv X S f) :=
  extendι_map F f ConstIndex.mk

/-- The structure map to the filtered colimit is pullback along the
corresponding projection of pro-objects. -/
@[reassoc (attr := simp)]
theorem constExtendIso_hom_π (X : Pro.{w, t} C) (i : X.I) :
    (constExtendIso F).hom.app (op (X.diagram.obj i)) ≫ (extend F).map (X.π i).op =
      extendι F X i :=
  (constExtendIso_hom_map F (X.π i)).trans (extendClass_id F X i)

end EtaleHomotopy.Pro

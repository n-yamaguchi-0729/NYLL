/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.Constant

/-!
# Maps out of a continuous extension

A natural transformation on constants determines a natural transformation
from the continuous extension to any contravariant functor on the
pro-category. The computation on classes gives naturality even for maps
without a chosen strict representative.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, w} D] {F : Cᵒᵖ ⥤ D}
  {G : (Pro.{w, t} C)ᵒᵖ ⥤ D} (α : F ⟶ (const C).op ⋙ G)

variable (X : Pro.{w, t} C)

omit [HasFilteredColimitsOfSize.{t, w} D] in
private theorem naturality_comp_const {S T : C} (a : S ⟶ T)
    (p : X ⟶ (const C).obj S) :
    F.map a.op ≫ α.app (op S) ≫ G.map p.op =
      α.app (op T) ≫ G.map (p ≫ (const C).map a).op := by
  rw [← Category.assoc, α.naturality, Category.assoc, op_comp, G.map_comp]
  rfl

/-- The projection cocone induced by a transformation on constants. -/
noncomputable def extendDescCocone : Cocone (X.diagram.op ⋙ F) where
  pt := G.obj (op X)
  ι :=
    { app := fun i ↦ α.app _ ≫ G.map (X.π i.unop).op
      naturality := fun {i j} a ↦ by
        refine (naturality_comp_const α X (X.diagram.map a.unop) (X.π j.unop)).trans ?_
        rw [π_naturality]
        exact (Category.comp_id _).symm }

/-- The component of the induced transformation at a pro-object. -/
noncomputable def extendDescApp : extendObj F X ⟶ G.obj (op X) :=
  colimit.desc _ (extendDescCocone α X)

/-- At a stage, one applies the given transformation and then pulls back
along the corresponding projection. -/
@[reassoc (attr := simp)]
theorem extendι_descApp (i : X.I) :
    extendι F X i ≫ extendDescApp α X =
      α.app (op (X.diagram.obj i)) ≫ G.map (X.π i).op :=
  colimit.ι_desc (extendDescCocone α X) (op i)

/-- Comparison formula for a class of maps into a fixed object. -/
theorem extendClass_descApp {T : C} (x : X.To T) :
    extendClass F X x ≫ extendDescApp α X =
      α.app (op T) ≫ G.map ((toConstEquiv X T).symm x).op := by
  obtain ⟨i, a, rfl⟩ := X.exists_stage x
  rw [extendClass_stage, Category.assoc, extendι_descApp, naturality_comp_const]
  exact congrArg (fun p : X ⟶ (const C).obj T ↦ α.app (op T) ≫ G.map p.op)
    ((toConstEquiv X T).eq_symm_apply.mpr (toConstEquiv_π_comp i a))

/-- Naturality of the comparison with respect to every pro-morphism. -/
theorem extendDescApp_naturality {Y : Pro.{w, t} C} (f : X ⟶ Y) :
    extendMap F f ≫ extendDescApp α X = extendDescApp α Y ≫ G.map f.op := by
  refine extend_hom_ext F Y fun j ↦ ?_
  rw [extendι_map_assoc, extendClass_descApp, extendι_descApp_assoc, ← G.map_comp,
    ← op_comp, ← toConstEquiv_comp_π, Equiv.symm_apply_apply]

/-- Extension of a natural transformation given on constant pro-objects. -/
noncomputable def extendDesc : extend F ⟶ G where
  app X := extendDescApp α X.unop
  naturality {_ _} f := extendDescApp_naturality α _ f.unop

end EtaleHomotopy.Pro

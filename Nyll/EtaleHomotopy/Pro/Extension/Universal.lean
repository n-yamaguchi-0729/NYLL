/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.Descent

/-!
# The universal property of continuous extension

The filtered-colimit extension is the left Kan extension along the
opposite of the constant embedding. Consequently any natural
transformation out of it is determined by its restriction to constants.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, w} D] {F : Cᵒᵖ ⥤ D}
  {G : (Pro.{w, t} C)ᵒᵖ ⥤ D} (α : F ⟶ (const C).op ⋙ G)

/-- The induced transformation agrees on constants with the given one. -/
@[reassoc]
theorem extendDesc_fac :
    (constExtendIso F).hom ≫ Functor.whiskerLeft (const C).op (extendDesc α) = α := by
  refine NatTrans.ext (funext fun S ↦ ?_)
  have h := extendι_descApp α ((const C).obj S.unop) ConstIndex.mk
  refine h.trans ?_
  change α.app S ≫ G.map (𝟙 _) = α.app S
  erw [G.map_id, Category.comp_id]

/-- Agreement on constants forces agreement on the entire pro-category. -/
theorem extendDesc_unique (γ : extend F ⟶ G)
    (h : (constExtendIso F).hom ≫ Functor.whiskerLeft (const C).op γ = α) :
    γ = extendDesc α := by
  refine NatTrans.ext (funext fun X ↦ extend_hom_ext F X.unop fun i ↦ ?_)
  change extendι F X.unop i ≫ γ.app X = extendι F X.unop i ≫ extendDescApp α X.unop
  erw [extendι_descApp, ← constExtendIso_hom_π, Category.assoc, γ.naturality,
    ← Category.assoc]
  exact congrArg (fun a ↦ a ≫ G.map (X.unop.π i).op)
    (NatTrans.congr_app h (op (X.unop.diagram.obj i)))

/-- The continuous extension is the left Kan extension along the
opposite of the constant embedding. -/
instance isLeftKanExtension_extend :
    (extend.{w, t} F).IsLeftKanExtension (constExtendIso F).hom where
  nonempty_isUniversal := by
    refine ⟨IsInitial.ofUniqueHom
      (fun s ↦ StructuredArrow.homMk (extendDesc s.hom) (extendDesc_fac s.hom)) ?_⟩
    intro s γ
    exact StructuredArrow.hom_ext _ _ (extendDesc_unique s.hom γ.right γ.w)

end EtaleHomotopy.Pro

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Extension.Functor
public import Nyll.EtaleHomotopy.Pro.Map

/-!
# Change of base category

Continuous extension commutes with precomposition. In particular, a
contravariant invariant which factors through a localization gives a
pro-invariant factoring through the corresponding pro-category.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t w' t' w'' t'' v u v' u' v'' u''

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

variable [HasFilteredColimitsOfSize.{t, w} E] (H : C ⥤ D) (F : Dᵒᵖ ⥤ E)

/-- Pullback of a class after change of base category. -/
theorem extendClass_mapTo (X : Pro.{w, t} C) {T : C} (x : X.To T) :
    extendClass F (mapObj H X) (mapTo H X x) = extendClass (H.op ⋙ F) X x := by
  obtain ⟨i, f, rfl⟩ := X.exists_stage x
  rfl

/-- Continuous extension of a composite and pullback of the continuous
extension give the same map on colimits. -/
theorem extendMap_map {X Y : Pro.{w, t} C} (f : X ⟶ Y) :
    extendMap F ((map H).map f) = extendMap (H.op ⋙ F) f := by
  refine extend_hom_ext (H.op ⋙ F) Y fun j ↦ ?_
  refine (extendι_map F ((map H).map f) j).trans ?_
  exact (extendClass_mapTo H F X (f.app j)).trans (extendι_map (H.op ⋙ F) f j).symm

/-- Extending after precomposition agrees with precomposing the extension
with the prolongation of the functor. -/
theorem extend_comp : extend.{w, t} (H.op ⋙ F) = (map H).op ⋙ extend F := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ ?_
  exact heq_of_eq (extendMap_map H F f.unop).symm

end EtaleHomotopy.Pro

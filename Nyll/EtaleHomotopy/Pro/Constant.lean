/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Levelwise

/-!
# The constant embedding

We use a singleton index in arbitrary independent object and morphism
universes. A map to a constant inverse system is precisely a colimit
class of maps to its value.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

/-- The one-object, one-arrow index of a constant system. -/
structure ConstIndex : Type w where

instance : Category.{t} ConstIndex.{w} where
  Hom _ _ := PUnit.{t+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : IsCofiltered.{t} ConstIndex.{w} where
  nonempty := ⟨⟨⟩⟩
  cone_objs _ _ := ⟨⟨⟩, PUnit.unit, PUnit.unit, trivial⟩
  cone_maps {_ _} _ _ := ⟨⟨⟩, PUnit.unit, rfl⟩

/-- The functor sending each object to its constant inverse system. -/
def const (C : Type u) [Category.{v} C] : C ⥤ Pro.{w, t} C :=
  Functor.const.{t} ConstIndex.{w} ⋙ ofFunctor ConstIndex C

/-- Maps from a pro-object to a constant system are classes of stage maps. -/
def toConstEquiv (X : Pro.{w, t} C) (T : C) : (X ⟶ (const C).obj T) ≃ X.To T where
  toFun f := f.app ConstIndex.mk
  invFun x := { app := fun _ ↦ x, naturality := fun _ ↦ X.post_id x }
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a constant source, the colimit of maps to a fixed object is the
ordinary hom set. -/
def constToEquiv (S T : C) : ((const.{w, t} C).obj S).To T ≃ (S ⟶ T) where
  toFun := ((const C).obj S).desc (fun _ f ↦ f) fun _ f ↦ Category.id_comp f
  invFun f := ((const C).obj S).stage ConstIndex.mk f
  left_inv x := by
    obtain ⟨i, f, rfl⟩ := ((const.{w, t} C).obj S).exists_stage x
    rfl
  right_inv _ := rfl

/-- The constant functor embeds the original category fully faithfully. -/
def constFullyFaithful (C : Type u) [Category.{v} C] : (const.{w, t} C).FullyFaithful where
  preimage {S T} f := constToEquiv S T (toConstEquiv _ T f)
  map_preimage {S T} f := by
    apply (toConstEquiv _ T).injective
    exact (constToEquiv S T).left_inv _
  preimage_map _ := rfl

instance : (const.{w, t} C).Full := (constFullyFaithful C).full
instance : (const.{w, t} C).Faithful := (constFullyFaithful C).faithful

end EtaleHomotopy.Pro

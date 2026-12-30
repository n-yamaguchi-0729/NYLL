/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Map

/-!
# Natural transformations on pro-objects

A natural transformation of functors can be evaluated at every stage
of a pro-object. Naturality for arbitrary pro-morphisms follows by
choosing a representative at one target stage at a time.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u v' u' v'' u''

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

variable {F G H : C ⥤ D}

/-- The natural transformation between the induced functors on pro-objects. -/
def mapNatTrans (α : F ⟶ G) : map.{w, t} F ⟶ map G where
  app X := strict (𝟭 X.I) (Functor.whiskerLeft X.diagram α)
  naturality {X Y} f := by
    refine hom_ext fun (j : Y.I) ↦ ?_
    change (mapObj F X).post (α.app (Y.diagram.obj j)) (mapTo F X (f.app j)) =
      (strict (X := mapObj F X) (Y := mapObj G X) (𝟭 X.I)
        (Functor.whiskerLeft X.diagram α)).pull (mapTo G X (f.app j))
    obtain ⟨i, a, ha⟩ := Hom.exists_stage f j
    rw [← ha]
    exact congrArg ((mapObj F X).stage i) (α.naturality a)

/-- The components of the induced transformation are induced by strict maps. -/
theorem mapNatTrans_app (α : F ⟶ G) (X : Pro.{w, t} C) :
    (mapNatTrans α).app X =
      strict (X := (map F).obj X) (Y := (map G).obj X) (𝟭 X.I)
        (Functor.whiskerLeft X.diagram α) := rfl

section

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]

/-- Taking the induced functor on pro-objects is functorial on natural
transformations. -/
def mapFunctor : (C ⥤ D) ⥤ (Pro.{w, t} C ⥤ Pro.{w, t} D) where
  obj := map
  map := mapNatTrans
  map_id _ := rfl
  map_comp _ _ := rfl

end

/-- A natural isomorphism of functors induces one on the pro-categories. -/
def mapNatIso (e : F ≅ G) : map.{w, t} F ≅ map G :=
  (mapFunctor C D).mapIso e

end EtaleHomotopy.Pro

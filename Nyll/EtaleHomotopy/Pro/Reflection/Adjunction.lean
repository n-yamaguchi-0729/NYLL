/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reflection.Universal
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Functoriality of completion along a class of targets

The universal maps of pro-objects determine the action on arbitrary
pro-morphisms. The indexing universe is chosen large enough to contain
all pairs consisting of a target and a map into its image.
-/

@[expose] public section

open CategoryTheory

universe w v u v' u'

namespace EtaleHomotopy.Pro.Reflection

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : D ⥤ C) [∀ S : C, IsCofiltered (StructuredArrow S F)]
  (X : Pro.{max w v u', v'} C) (Y Z : Pro.{max w v u', v'} D)

/-- The universal map gives the hom-set equivalence for the pro-categories. -/
def adjointEquiv : (obj F X ⟶ Y) ≃ (X ⟶ (Pro.map F).obj Y) := homEquiv F X Y

theorem adjointEquiv_apply (g : obj F X ⟶ Y) :
    adjointEquiv F X Y g = unit F X ≫ (Pro.map F).map g := rfl

theorem adjointEquiv_naturality (g : Y ⟶ Z) (h : obj F X ⟶ Y) :
    adjointEquiv F X Z (h ≫ g) = adjointEquiv F X Y h ≫ (Pro.map F).map g := by
  erw [adjointEquiv_apply, adjointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Completion into pro-objects of `D`, with arbitrary pro-maps on the source. -/
def completion : Pro.{max w v u', v'} C ⥤ Pro.{max w v u', v'} D :=
  Adjunction.leftAdjointOfEquiv (adjointEquiv F) (adjointEquiv_naturality F)

/-- A left adjoint to prolongation of the given functor on pro-objects. -/
def adjunction : completion.{w} F ⊣ Pro.map F :=
  Adjunction.adjunctionOfEquivLeft (adjointEquiv F) (adjointEquiv_naturality F)

/-- Its unit is the family of all stage maps defining the completion. -/
theorem adjunction_unit :
    (adjunction F).unit.app X = unit F X := by
  change adjointEquiv F X (obj F X) (𝟙 _) = _
  erw [adjointEquiv_apply, CategoryTheory.Functor.map_id, Category.comp_id]

variable {X} {X' : Pro.{max w v u', v'} C}

@[reassoc]
theorem unit_naturality (f : X ⟶ X') :
    f ≫ unit F X' = unit F X ≫ (Pro.map F).map ((completion F).map f) := by
  rw [← adjunction_unit, ← adjunction_unit]
  exact (adjunction F).unit.naturality f

end EtaleHomotopy.Pro.Reflection

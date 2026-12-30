/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Yoneda

/-!
# Pro-objects and their indexing categories

A pro-object consists of a diagram indexed by a cofiltered category.
The object and morphism universes of the index are independent of
each other and of the universes of the target category.

The construction follows Friedlander, *Étale Homotopy of Simplicial
Schemes*, pp. 35–36. A presentation is retained so that strict maps
and explicit refinements can be used.
-/

@[expose] public section

open CategoryTheory

universe w t v u

namespace EtaleHomotopy

/-- A pro-object with specified cofiltered diagram. The universes
`w` and `t` control the objects and arrows of the index, respectively. -/
structure Pro (C : Type u) [Category.{v} C] where
  /-- Index of the inverse system. -/
  I : Type w
  /-- Arrows of the index point from finer to coarser objects. -/
  [cat : Category.{t} I]
  /-- The index is nonempty and admits common refinements and equalizations. -/
  [cofiltered : IsCofiltered I]
  /-- The inverse system. -/
  diagram : I ⥤ C

namespace Pro

attribute [instance] cat cofiltered

variable {C : Type u} [Category.{v} C]

/-- Regard a cofiltered diagram as a pro-object. -/
def of {I : Type w} [Category.{t} I] [IsCofiltered I] (F : I ⥤ C) : Pro.{w, t} C :=
  ⟨I, F⟩

/-- The index of a pro-object given by a diagram. -/
theorem of_I {I : Type w} [Category.{t} I] [IsCofiltered I] (F : I ⥤ C) :
    (of F).I = I := rfl

/-- Recovering the given diagram from its pro-object is definitional. -/
theorem of_diagram {I : Type w} [Category.{t} I] [IsCofiltered I] (F : I ⥤ C) :
    (of F).diagram = F := rfl

/-- Reindex an inverse system along a functor of index categories. -/
def reindex (X : Pro.{w, t} C) {J : Type*} [Category* J] [IsCofiltered J]
    (a : J ⥤ X.I) : Pro C :=
  of (a ⋙ X.diagram)

end Pro

end EtaleHomotopy

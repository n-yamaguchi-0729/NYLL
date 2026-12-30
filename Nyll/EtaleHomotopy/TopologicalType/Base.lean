/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Index
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The domain of the étale topological type

A common family of geometric points is fixed before forming a diagram of
schemes, as in Friedlander, p. 33. Every small collection of locally noetherian
simplicial schemes admits such a common family.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace PointFamily

/-- A simplicial scheme whose levels are locally noetherian and seen by the chosen
test fields. -/
def admissible (P : PointFamily.{u}) : ObjectProperty (SimplicialObject Scheme.{u}) :=
  fun X => LocallyNoetherianLevels X ∧ ∀ s, P.Covers (X.obj s)

/-- Full subcategory on the admissible simplicial schemes. -/
abbrev Base (P : PointFamily.{u}) := P.admissible.FullSubcategory

variable {P : PointFamily.{u}}

instance (X : P.Base) : LocallyNoetherianLevels X.obj := X.property.1

theorem covers_levels (X : P.Base) (s : SimplexCategoryᵒᵖ) : P.Covers (X.obj.obj s) :=
  X.property.2 s

/-- The forgetful functor from the admissible bases is fully faithful. -/
def forgetBase (P : PointFamily.{u}) : P.Base ⥤ SimplicialObject Scheme.{u} :=
  P.admissible.ι

instance (P : PointFamily.{u}) : P.forgetBase.Faithful :=
  inferInstanceAs P.admissible.ι.Faithful

instance (P : PointFamily.{u}) : P.forgetBase.Full :=
  inferInstanceAs P.admissible.ι.Full

/-- Bundle a simplicial scheme together with the adequacy of its geometric points. -/
def base (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u})
    [h : LocallyNoetherianLevels X] (hc : ∀ s, P.Covers (X.obj s)) : P.Base :=
  ⟨X, h, hc⟩

/-- One set of geometric test fields for all degrees of every member of a small family. -/
def ofSimplicialSchemes {J : Type u} (X : J → SimplicialObject Scheme.{u}) :
    PointFamily.{u} :=
  ofSchemes (fun j : J × SimplexCategoryᵒᵖ => (X j.1).obj j.2)

theorem covers_ofSimplicialSchemes {J : Type u} (X : J → SimplicialObject Scheme.{u})
    (j : J) (s : SimplexCategoryᵒᵖ) :
    (ofSimplicialSchemes X).Covers ((X j).obj s) :=
  covers_ofSchemes (fun k : J × SimplexCategoryᵒᵖ => (X k.1).obj k.2) (j, s)

/-- Lift a small diagram without any change to its maps. -/
def liftDiagram {J : Type u} [Category* J] (X : J ⥤ SimplicialObject Scheme.{u})
    (h : ∀ j, LocallyNoetherianLevels (X.obj j)) : J ⥤ (ofSimplicialSchemes X.obj).Base where
  obj j := ⟨X.obj j, h j, covers_ofSimplicialSchemes X.obj j⟩
  map f := ObjectProperty.homMk (X.map f)
  map_id j := ObjectProperty.hom_ext _ (X.map_id j)
  map_comp f g := ObjectProperty.hom_ext _ (X.map_comp f g)

theorem liftDiagram_forget {J : Type u} [Category* J] (X : J ⥤ SimplicialObject Scheme.{u})
    (h : ∀ j, LocallyNoetherianLevels (X.obj j)) :
    liftDiagram X h ⋙ (ofSimplicialSchemes X.obj).forgetBase = X := rfl

end PointFamily

end EtaleHomotopy

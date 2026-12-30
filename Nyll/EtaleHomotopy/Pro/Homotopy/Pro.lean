/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Category
public import Nyll.EtaleHomotopy.Pro.Simplicial.Basic

/-!
# Pro-objects in the homotopy category

Pass to the homotopy category at each stage. A strict map consisting of
a cofinal reindexing followed by weak equivalences gives an isomorphism
in the pro-homotopy category.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy

/-- The pro-category of the homotopy category, with diagrams indexed in
the universe of simplicial sets. Arbitrary index sizes are supported via
`Pro.{w, t} HoSSet.{u}`. -/
abbrev ProHoSSet := Pro.{u + 1, u + 1} HoSSet.{u}

namespace ProSSet

/-- The functor sending a pro-simplicial set to its pro-homotopy type. -/
noncomputable def toProHoSSet :
    Pro.{w, t} SSet.{u} ⥤ Pro.{w, t} HoSSet.{u} :=
  Pro.map simplicialHomotopyType

/-- A strict map that is a weak equivalence at every stage and is
indexed by an initial functor induces a pro-isomorphism of homotopy types. -/
theorem isIso_toProHoSSet_map_strict {X Y : Pro.{w, t} SSet.{u}}
    (a : Y.I ⥤ X.I) [ha : a.Initial] (φ : a ⋙ X.diagram ⟶ Y.diagram)
    (h : ∀ j, simplicialWeakEquivalences (φ.app j)) :
    IsIso (toProHoSSet.map (Pro.strict a φ : X ⟶ Y)) := by
  let ψ := Functor.whiskerRight φ simplicialHomotopyType
  have hψ : ∀ j, IsIso (ψ.app j) := fun j ↦ isIso_simplicialHomotopyType_map (h j)
  exact @Pro.isIso_strict _ _ (toProHoSSet.obj X) (toProHoSSet.obj Y) a ha ψ hψ

/-- A comparison on a fixed index gives the same criterion with no
cofinality condition to check. -/
theorem isIso_toProHoSSet_map_ofFunctor {I : Type w} [Category.{t} I] [IsCofiltered I]
    {F G : I ⥤ SSet.{u}} (φ : F ⟶ G)
    (h : ∀ i, simplicialWeakEquivalences (φ.app i)) :
    IsIso (toProHoSSet.map ((Pro.ofFunctor I _).map φ)) :=
  @isIso_toProHoSSet_map_strict (Pro.of F) (Pro.of G) (𝟭 I)
    (inferInstanceAs ((𝟭 I).Initial)) φ h

end ProSSet

end EtaleHomotopy

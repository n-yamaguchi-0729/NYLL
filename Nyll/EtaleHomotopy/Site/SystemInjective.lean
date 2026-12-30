/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Nyll.EtaleHomotopy.Site.RestrictionInjective
public import Nyll.EtaleHomotopy.Site.Reindex

/-!
# Injective coefficient systems on the levels of a diagram

Passing from a system to a sheaf preserves monomorphisms by exactness
of sheafification. The right adjoint therefore sends injective sheaves
to injective systems. After restriction to a diagram of levels we also
recover an injective sheaf at each individual level.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  (X : J ⥤ Scheme.{u}) (C : Type*) [Category* C] [Abelian C]
  [HasSheafify (etaleTopology X) C]

instance : (levelSystem X C).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (systemAdjunction X C)

variable [∀ i j : J, Finite (i ⟶ j)]
  [HasColimitsOfSize.{u, u + 1} C] [AB5OfSize.{u, u + 1} C]

theorem injective_reindex_level (a : K ⥤ J)
    (I : Sheaf (etaleTopology X) C) [Injective I] (k : K) :
    Injective ((restrictSheaf (a ⋙ X) k C).obj ((reindexSheaf X a C).obj I)) :=
  Injective.of_iso ((reindexSheafLevel X a C k).app I).symm inferInstance

end EtaleHomotopy

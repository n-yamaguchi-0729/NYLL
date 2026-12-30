/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Both adjoints to restriction of sheaves

The inclusion of any one level is continuous and cocontinuous. For
coefficients admitting limits and colimits of the indicated sizes, one
gets the right adjoint by right Kan extension, and the left adjoint by
sheafifying the left Kan extension. In particular restriction preserves
all existing limits and colimits, and the right adjoint takes injectives
to injectives. See Friedlander, *Étale Homotopy of Simplicial Schemes*,
Propositions 2.2 and 2.4.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open CategoryTheory.Limits

noncomputable section

variable (X : J ⥤ Scheme.{u}) (n : J) (C : Type*) [Category* C]

instance : (levelInclusion X n).IsCocontinuous
    (X.obj n).smallEtaleTopology (etaleTopology X) where
  cover_lift h := (mem_etaleTopology_iff_level _).mp h

section Right

variable [HasLimitsOfSize.{u, u + 1} C]

/-- Right Kan extension from the ordinary small étale site in one degree. -/
abbrev rightExtension :
    Sheaf (X.obj n).smallEtaleTopology C ⥤ Sheaf (etaleTopology X) C :=
  (levelInclusion X n).sheafPushforwardCocontinuous C _ _

/-- Right adjoint to restriction of sheaves to one level. -/
def restrictionRightAdjunction : restrictSheaf X n C ⊣ rightExtension X n C :=
  (levelInclusion X n).sheafAdjunctionCocontinuous C _ _

instance : (restrictSheaf X n C).IsLeftAdjoint :=
  (restrictionRightAdjunction X n C).isLeftAdjoint

instance : (rightExtension X n C).IsRightAdjoint :=
  (restrictionRightAdjunction X n C).isRightAdjoint

end Right

section Left

variable [HasColimitsOfSize.{u, u + 1} C] [HasWeakSheafify (etaleTopology X) C]

/-- Sheafification of the left Kan extension from one level. -/
abbrev leftExtension :
    Sheaf (X.obj n).smallEtaleTopology C ⥤ Sheaf (etaleTopology X) C :=
  Functor.sheafPullbackConstruction.sheafPullback (levelInclusion X n) C _ _

/-- Left adjoint to restriction of sheaves to one level. -/
def restrictionLeftAdjunction : leftExtension X n C ⊣ restrictSheaf X n C :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (levelInclusion X n) C _ _

instance : (leftExtension X n C).IsLeftAdjoint :=
  (restrictionLeftAdjunction X n C).isLeftAdjoint

end Left

instance [HasLimitsOfSize.{u, u + 1} C] [HasColimitsOfSize.{u, u + 1} C]
    [HasWeakSheafify (etaleTopology X) C] :
    (rightExtension X n C).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (restrictionRightAdjunction X n C)

end

end EtaleHomotopy

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.WholeBaseChange
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Sheaves attached to systems of coefficients on the index category

The sheaf associated to a diagram indexed only by the level
is left adjoint to evaluation on all the whole levels. This adjunction
identifies its inverse image under arbitrary maps of diagrams.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {ι : Type} [SmallCategory ι]

open CategoryTheory.Limits

noncomputable section

open EtaleOpen

variable (X : ι ⥤ Scheme.{u}) (C : Type*) [Category* C]

/-- The system of sections on the whole levels. -/
abbrev levelSystem : Sheaf (etaleTopology X) C ⥤ ιᵒᵖ ⥤ C :=
  sheafToPresheaf (etaleTopology X) C ⋙ (Functor.whiskeringLeft _ _ C).obj (whole X).op

/-- Sheafification of the presheaf attached to a system on the index category. -/
abbrev sheafOfSystem [HasWeakSheafify (etaleTopology X) C] :
    (ιᵒᵖ ⥤ C) ⥤ Sheaf (etaleTopology X) C :=
  (Functor.whiskeringLeft _ _ C).obj (projection X).op ⋙
    presheafToSheaf (etaleTopology X) C

/-- The adjunction for systems of coefficients. -/
def systemAdjunction [HasWeakSheafify (etaleTopology X) C] :
    sheafOfSystem X C ⊣ levelSystem X C :=
  ((projectionAdjunction X).op.whiskerLeft C).comp (sheafificationAdjunction _ _)

variable {X C} {Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X) (C : Type*) [Category* C]

/-- Evaluation on the whole levels commutes with direct image along any
map of diagrams of schemes. -/
def levelSystemPushforward :
    levelSystem Y C ≅ sitePushforward f C ⋙ levelSystem X C :=
  Functor.isoWhiskerLeft (sheafToPresheaf (etaleTopology Y) C)
    ((Functor.whiskeringLeft ιᵒᵖ (EtaleOpen Y)ᵒᵖ C).mapIso
      (NatIso.op (siteMapWhole f)))

variable [HasColimitsOfSize.{u, u + 1} C] [HasWeakSheafify (etaleTopology X) C]
  [HasWeakSheafify (etaleTopology Y) C]

/-- Inverse image of a sheaf coming from the index category is the
sheaf attached to the same system on the source diagram. -/
def sheafOfSystemPullback :
    sheafOfSystem Y C ≅ sheafOfSystem X C ⋙ sitePullback f C :=
  ((systemAdjunction Y C).ofNatIsoRight (levelSystemPushforward f C)).leftAdjointUniq
    ((systemAdjunction X C).comp (siteAdjunction f C))

end

end EtaleHomotopy

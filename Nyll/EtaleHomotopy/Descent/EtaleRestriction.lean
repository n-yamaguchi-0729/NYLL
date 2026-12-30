/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.EtaleComposition
public import Nyll.EtaleHomotopy.Site.EtalePullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ExactnessUnconditional

/-!
# Inverse image along a levelwise étale map

The inverse image is restriction along composition of étale opens. In
each degree it is the ordinary étale restriction of the corresponding
row. Since ordinary restriction has an exact left adjoint, the rows of
the inverse image of an injective sheaf are injective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)
open Stacks.EtaleCohomology (etaleRestriction)

noncomputable section

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) [∀ n, Etale (f.app n)]

/-- Composition of simplicial étale opens is ordinary étale composition in each row. -/
def siteComposeLevel (n : SimplexCategoryᵒᵖ) :
    levelInclusion Y n ⋙ siteCompose f ≅ smallEtaleCompose (f.app n) ⋙ levelInclusion X n :=
  Iso.refl _

instance : (siteCompose f).IsContinuous (etaleTopology Y) (etaleTopology X) where
  op_comp_isSheaf_of_types F := by
    apply (isSheaf_of_types_iff_level _).mpr
    intro n
    have : (levelInclusion Y n ⋙ siteCompose f).IsContinuous
        (Y.obj n).smallEtaleTopology (etaleTopology X) :=
      Functor.isContinuous_comp' (siteComposeLevel f n).symm _
        (X.obj n).smallEtaleTopology _
    exact (levelInclusion Y n ⋙ siteCompose f).op_comp_isSheaf_of_types _ _ F

/-- Inverse image along a levelwise étale map is restriction along composition. -/
def inverseImageIsoRestriction :
    inverseImage f ≅
      (siteCompose f).sheafPushforwardContinuous Ab.{u + 1} (etaleTopology Y) (etaleTopology X) :=
  (siteAdjunction f Ab.{u + 1}).leftAdjointUniq
    ((siteComposeAdjunction f).sheafPushforwardContinuous (etaleTopology Y) (etaleTopology X))

/-- Row restriction commutes with inverse image along a levelwise étale map. -/
def inverseImageLevel (n : SimplexCategoryᵒᵖ) :
    inverseImage f ⋙ restrictSheaf Y n Ab.{u + 1} ≅
      restrictSheaf X n Ab.{u + 1} ⋙ etaleRestriction.{u, u + 1} (f.app n) :=
  Functor.isoWhiskerRight (inverseImageIsoRestriction f) (restrictSheaf Y n Ab.{u + 1})

/-- Each row of the inverse image of an injective abelian sheaf is injective. -/
theorem injective_restrict_inverseImage (n : SimplexCategoryᵒᵖ) (I : AbelianSheaf X)
    [Injective I] :
    Injective ((restrictSheaf Y n Ab.{u + 1}).obj ((inverseImage f).obj I)) :=
  Injective.of_iso ((inverseImageLevel f n).app I).symm
    ((restrictSheaf X n Ab.{u + 1} ⋙ etaleRestriction.{u, u + 1} (f.app n)).injective_obj I)

end

end EtaleHomotopy

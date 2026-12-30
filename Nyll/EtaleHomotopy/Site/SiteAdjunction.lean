/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteMap

/-!
# Direct and inverse images on the étale site of a diagram

The direct image is given by precomposition. Its left adjoint is
sheafification of the pointwise left Kan extension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {ι : Type} [SmallCategory ι]

open CategoryTheory.Limits

noncomputable section

variable {X Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X)

instance : (siteMap f).IsContinuous (etaleTopology X) (etaleTopology Y) where
  op_comp_isSheaf_of_types F := by
    apply (isSheaf_of_types_iff_level _).mpr
    intro n
    have : (levelInclusion X n ⋙ siteMap f).IsContinuous
        (X.obj n).smallEtaleTopology (etaleTopology Y) :=
      Functor.isContinuous_comp' (siteMapLevel f n).symm _
        (Y.obj n).smallEtaleTopology _
    exact (levelInclusion X n ⋙ siteMap f).op_comp_isSheaf_of_types _ _ F

variable (C : Type*) [Category* C]

/-- Direct image of étale sheaves on diagrams of schemes. -/
abbrev sitePushforward : Sheaf (etaleTopology Y) C ⥤ Sheaf (etaleTopology X) C :=
  (siteMap f).sheafPushforwardContinuous C _ _

/-- Direct image of sheaves for the ordinary small étale site. -/
abbrev ordinaryPushforward {S T : Scheme.{u}} (g : S ⟶ T) :
    Sheaf S.smallEtaleTopology C ⥤ Sheaf T.smallEtaleTopology C :=
  (pullbackEtale g).sheafPushforwardContinuous C _ _

/-- Direct image commutes with restriction to a given level. -/
def sitePushforwardLevel (n : ι) :
    sitePushforward f C ⋙ restrictSheaf X n C ≅
      restrictSheaf Y n C ⋙ ordinaryPushforward C (f.app n) := by
  have := Functor.isContinuous_comp (pullbackEtale (f.app n)) (levelInclusion Y n)
    (X.obj n).smallEtaleTopology (Y.obj n).smallEtaleTopology (etaleTopology Y)
  exact Functor.sheafPushforwardContinuousComp' (siteMapLevel f n) C _
    (etaleTopology X) _ ≪≫ (Functor.sheafPushforwardContinuousComp (pullbackEtale (f.app n))
      (levelInclusion Y n) C _ (Y.obj n).smallEtaleTopology _).symm

variable [HasColimitsOfSize.{u, u + 1} C] [HasWeakSheafify (etaleTopology Y) C]

/-- Inverse image of sheaves on diagrams of schemes. -/
abbrev sitePullback : Sheaf (etaleTopology X) C ⥤ Sheaf (etaleTopology Y) C :=
  Functor.sheafPullbackConstruction.sheafPullback (siteMap f) C _ _

/-- The inverse and direct image adjunction. -/
def siteAdjunction : sitePullback f C ⊣ sitePushforward f C :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (siteMap f) C _ _

instance : (sitePullback f C).IsLeftAdjoint := (siteAdjunction f C).isLeftAdjoint

end

end EtaleHomotopy

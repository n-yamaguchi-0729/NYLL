/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.InverseImage
public import Nyll.EtaleHomotopy.Site.Reindex
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Restriction of diagrams and inverse image

On direct images, base change of the underlying étale opens commutes
with a change of index. Taking its mate gives the comparison on inverse
images. The adjunction formula below fixes the direction of the map.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X) (a : K ⥤ J)

/-- Reindexing commutes with direct image. -/
def reindexPushforward (C : Type*) [Category* C] :
    sitePushforward f C ⋙ reindexSheaf X a C ≅
      reindexSheaf Y a C ⋙ sitePushforward (Functor.whiskerLeft a f) C :=
  Iso.refl _

/-- The canonical base change transformation on the inverse images. -/
def reindexPullbackHom :
    reindexSheaf X a Ab.{u + 1} ⋙ inverseImage (Functor.whiskerLeft a f) ⟶
      inverseImage f ⋙ reindexSheaf Y a Ab.{u + 1} :=
  (mateEquiv (siteAdjunction f Ab.{u + 1})
    (siteAdjunction (Functor.whiskerLeft a f) Ab.{u + 1})).symm
      (reindexPushforward f a _).hom

/-- Adjunction transposes the transformation to the restriction of the unit. -/
theorem reindexPullbackHom_homEquiv (F : AbelianSheaf X) :
    (siteAdjunction (Functor.whiskerLeft a f) Ab.{u + 1}).homEquiv _ _
      ((reindexPullbackHom f a).app F) =
        (reindexSheaf X a Ab.{u + 1}).map ((siteAdjunction f Ab.{u + 1}).unit.app F) := by
  rw [Adjunction.homEquiv_unit]
  refine (unit_mateEquiv_symm (siteAdjunction f Ab.{u + 1})
    (siteAdjunction (Functor.whiskerLeft a f) Ab.{u + 1})
    (reindexPushforward f a _).hom F).symm.trans ?_
  exact Category.comp_id _

end EtaleHomotopy

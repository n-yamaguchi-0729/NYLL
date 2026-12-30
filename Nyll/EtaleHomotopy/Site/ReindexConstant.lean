/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SystemBaseChange

/-!
# Base change on restricted constant sheaves

Both ways around the square of inverse image and restriction have
the same adjoint section on the whole levels. This compatibility
also determines the square on cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open EtaleOpen

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X) (a : K ⥤ J) (R : Ab.{u + 1})

theorem reindexConstant_system {F : AbelianSheaf X}
    (g : (constantSheaf (etaleTopology X) _).obj R ⟶ F) :
    (systemAdjunction (a ⋙ X) _).homEquiv ((Functor.const _).obj R) _
        ((reindexConstant X a _ R).hom ≫ (reindexSheaf X a _).map g) =
      Functor.whiskerLeft a.op
        ((systemAdjunction X _).homEquiv ((Functor.const _).obj R) F g) := by
  erw [systemAdjunction_constant, systemAdjunction_constant]
  let Z := a ⋙ X
  let D := (Functor.const (EtaleOpen X)ᵒᵖ).obj R
  let L := reindexOpen X a
  change Functor.whiskerLeft (whole Z).op
      (toSheafify (etaleTopology Z) (L.op ⋙ D) ≫
        ((L.pushforwardContinuousSheafificationCompatibility Ab.{u + 1} _ _).hom.app D).hom ≫
          Functor.whiskerLeft L.op g.hom) =
    Functor.whiskerLeft a.op (Functor.whiskerLeft (whole X).op
      (toSheafify (etaleTopology X) D ≫ g.hom))
  erw [← Category.assoc, Functor.toSheafify_pullbackSheafificationCompatibility]
  rfl

private theorem unit_restrict :
    Functor.whiskerLeft a.op ((systemAdjunction X _).homEquiv ((Functor.const _).obj R) _
      ((siteAdjunction f _).unit.app ((constantSheaf (etaleTopology X) _).obj R))) =
    Functor.whiskerLeft a.op
      ((systemAdjunction Y _).homEquiv ((Functor.const _).obj R) _
        ((sheafOfSystemPullback f _).hom.app ((Functor.const _).obj R))) ≫
      (levelSystemPushforward (Functor.whiskerLeft a f) _).hom.app
        ((reindexSheaf Y a _).obj
          ((inverseImage f).obj ((constantSheaf (etaleTopology X) _).obj R))) := by
  apply NatTrans.ext
  funext k
  have h := congrArg (fun g => g.app (a.op.obj k))
    (sheafOfSystemPullback_unit f ((Functor.const _).obj R))
  erw [NatTrans.comp_app] at h
  let D := (Functor.const Jᵒᵖ).obj R
  let u := ((systemAdjunction Y _).homEquiv D _ ((sheafOfSystemPullback f _).hom.app D))
  exact h.symm.trans (congrArg (u.app (a.op.obj k) ≫ ·)
    (levelSystemPushforward_reindex f a
      ((inverseImage f).obj ((constantSheaf (etaleTopology X) _).obj R)) k).symm)

private theorem map_restrict :
    (siteAdjunction (Functor.whiskerLeft a f) _).homEquiv _ _
      ((inverseImage (Functor.whiskerLeft a f)).map (reindexConstant X a _ R).hom ≫
        (reindexPullbackHom f a).app ((constantSheaf (etaleTopology X) _).obj R)) =
      (reindexConstant X a _ R).hom ≫ (reindexSheaf X a _).map
        ((siteAdjunction f _).unit.app ((constantSheaf (etaleTopology X) _).obj R)) := by
  erw [Adjunction.homEquiv_naturality_left, reindexPullbackHom_homEquiv]
  rfl

/-- The constant sheaf comparison is compatible with change of diagram and base. -/
theorem reindexConstant_pullback :
    (sheafOfSystemPullback (Functor.whiskerLeft a f) _).hom.app ((Functor.const _).obj R) ≫
        (inverseImage (Functor.whiskerLeft a f)).map (reindexConstant X a _ R).hom ≫
          (reindexPullbackHom f a).app ((constantSheaf (etaleTopology X) _).obj R) =
      (reindexConstant Y a _ R).hom ≫
        (reindexSheaf Y a _).map
          ((sheafOfSystemPullback f _).hom.app ((Functor.const _).obj R)) := by
  let F := (inverseImage f).obj ((constantSheaf (etaleTopology X) _).obj R)
  let V := (reindexSheaf Y a _).obj F
  apply ((systemAdjunction (a ⋙ Y) _).homEquiv ((Functor.const _).obj R) V).injective
  apply (cancel_mono ((levelSystemPushforward (Functor.whiskerLeft a f) _).hom.app V)).mp
  refine (sheafOfSystemPullback_homEquiv _ _ _).trans ?_
  have h := map_restrict f a R
  refine (congrArg ((systemAdjunction (a ⋙ X) _).homEquiv ((Functor.const _).obj R) _) h).trans ?_
  refine (reindexConstant_system a R _).trans ?_
  refine (unit_restrict f a R).trans ?_
  exact congrArg (· ≫ (levelSystemPushforward (Functor.whiskerLeft a f) _).hom.app V)
    (reindexConstant_system a R
      ((sheafOfSystemPullback f _).hom.app ((Functor.const _).obj R))).symm

end EtaleHomotopy

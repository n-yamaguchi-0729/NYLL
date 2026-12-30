/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.InverseImage
public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Nyll.EtaleHomotopy.Site.OrdinaryPullback
public import Nyll.EtaleHomotopy.Site.RightExtensionBaseChange

/-!
# Inverse image commutes with restriction to one level

The base change map is the mate of the direct image comparison.
Its conjugate is the right Kan extension comparison, hence invertible.
This applies to every morphism of diagrams of schemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J] {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X)
  (n : J)

/-- The comparison between ordinary inverse image and the restriction of
inverse image on the diagram. -/
abbrev inverseImageRestrictionHom :
    restrictSheaf X n Ab.{u + 1} ⋙ ordinaryPullback (f.app n) ⟶
      inverseImage f ⋙ restrictSheaf Y n Ab.{u + 1} :=
  (mateEquiv (siteAdjunction f Ab.{u + 1}) (ordinaryAdjunction (f.app n))).symm
    (sitePushforwardLevel f Ab.{u + 1} n).hom

instance : IsIso (inverseImageRestrictionHom f n) := by
  let a := siteAdjunction f Ab.{u + 1}
  let b := ordinaryAdjunction (f.app n)
  let c := restrictionRightAdjunction X n Ab.{u + 1}
  let d := restrictionRightAdjunction Y n Ab.{u + 1}
  have : IsIso (conjugateEquiv (a.comp d) (c.comp b) (inverseImageRestrictionHom f n)) := by
    rw [← iterated_mateEquiv_conjugateEquiv]
    change IsIso (mateEquiv d c ((mateEquiv a b) ((mateEquiv a b).symm
      (sitePushforwardLevel f Ab.{u + 1} n).hom)))
    rw [Equiv.apply_symm_apply]
    exact inferInstanceAs (IsIso (rightExtensionPushforwardHom f n Ab.{u + 1}))
  exact conjugateEquiv_of_iso (a.comp d) (c.comp b) _

/-- The restriction of inverse image on the diagram is ordinary inverse image. -/
def inverseImageRestriction :
    restrictSheaf X n Ab.{u + 1} ⋙ ordinaryPullback (f.app n) ≅
      inverseImage f ⋙ restrictSheaf Y n Ab.{u + 1} :=
  asIso (inverseImageRestrictionHom f n)

/-- The ordinary adjoint of the comparison is induced by the unit of inverse image
on the diagram followed by the levelwise direct image comparison. -/
theorem inverseImageRestriction_homEquiv (F : AbelianSheaf X) :
    (ordinaryAdjunction (f.app n)).homEquiv _ _ ((inverseImageRestriction f n).hom.app F) =
      (restrictSheaf X n Ab.{u + 1}).map ((siteAdjunction f Ab.{u + 1}).unit.app F) ≫
        (sitePushforwardLevel f Ab.{u + 1} n).hom.app ((inverseImage f).obj F) := by
  rw [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm (siteAdjunction f Ab.{u + 1}) (ordinaryAdjunction (f.app n))
    (sitePushforwardLevel f Ab.{u + 1} n).hom F).symm

/-- The levelwise direct image comparison applied to the whole schemes
agrees with evaluation of the comparison of systems. -/
theorem levelSystemPushforward_whole (F : AbelianSheaf Y) :
    ((levelSystemPushforward f Ab.{u + 1}).hom.app F).app (op n) ≫
        (levelSections (X.obj n)).map ((sitePushforwardLevel f Ab.{u + 1} n).hom.app F) =
      (ordinarySectionsPushforward (f.app n)).hom.app
        ((restrictSheaf Y n Ab.{u + 1}).obj F) := by
  let T := Scheme.Etale.mk (𝟙 (X.obj n))
  change F.obj.map ((siteMapWhole f).hom.app n).op ≫
      (𝟙 _ ≫ F.obj.map ((siteMapLevel f n).inv.app T).op) ≫ 𝟙 _ =
    F.obj.map ((levelInclusion Y n).map (ordinaryPullbackWhole (f.app n)).hom).op
  erw [Category.id_comp, Category.comp_id, ← F.obj.map_comp, ← op_comp]
  apply congrArg F.obj.map
  apply congrArg Quiver.Hom.op
  exact EtaleOpen.whole_ext (Category.id_comp _)

end EtaleHomotopy

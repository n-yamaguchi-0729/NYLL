/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SystemBaseChange
public import Nyll.EtaleHomotopy.Descent.RefinementWhole
public import Nyll.EtaleHomotopy.Site.EtalePullback

/-!
# Pullback of a section represented by the constant integer sheaf

The comparison term of the simplex resolution in degree zero is the
canonical comparison of constant sheaves. Hence a section represented
by a map out of this sheaf pulls back by the inverse image unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open EtaleOpen SimplexResolution

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X)

/-- The augmentation target is the constant system of integers. -/
theorem pullbackIntegers_hom :
    (pullbackIntegers f).hom =
      (sheafOfSystemPullback f _).hom.app
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
  let p (W : SimplicialObject Scheme.{u}) := presheafToSheaf (etaleTopology W) Ab.{u + 1}
  let D := (Functor.const (SimplexCategoryᵒᵖ)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  change (p Y).map (𝟙 _) ≫ (sheafOfSystemPullback f _).hom.app D ≫
    (inverseImage f).map ((p X).map (𝟙 _)) = _
  erw [(p X).map_id, (p Y).map_id, (inverseImage f).map_id,
    Category.id_comp, Category.comp_id]

variable {F : AbelianSheaf X}
  (a : (constantSheaf (etaleTopology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ F)

/-- Regard a section represented by the constant integer sheaf as a family. -/
abbrev integerSection :
    (Functor.const (EtaleOpen X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ F.obj :=
  (sheafificationAdjunction (etaleTopology X) Ab.{u + 1}).homEquiv _ F a

/-- The global section associated with the pullback agrees with the unit
of the site adjunction on each pulled back étale open. -/
theorem integerSection_pullback :
    Functor.whiskerLeft (siteMap f).op
        (integerSection ((pullbackIntegers f).hom ≫ (inverseImage f).map a)) =
      integerSection a ≫ ((siteAdjunction f _).unit.app F).hom := by
  let G := (inverseImage f).obj F
  let d := (siteAdjunction f Ab.{u + 1}).unit.app F
  let b := (pullbackIntegers f).hom ≫ (inverseImage f).map a
  have t : (siteAdjunction f _).homEquiv _ _ ((inverseImage f).map a) = a ≫ d :=
    ((siteAdjunction f _).unit.naturality a).symm
  have h := sheafOfSystemPullback_homEquiv f
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ((inverseImage f).map a)
  erw [t, ← pullbackIntegers_hom, systemAdjunction_constant, systemAdjunction_constant,
    Adjunction.homEquiv_naturality_right] at h
  apply Sections.vertex_ext
  let s := op ⦋0⦌
  let k := (siteMapWhole f).hom.app s
  let c : Cone G.obj := ⟨(AddCommGrpCat.of (ULift.{u + 1} ℤ)), integerSection b⟩
  exact (c.w k.op).symm.trans (NatTrans.congr_app h (op s))

/-- Restrict the pulled back section to any test object on the new site. -/
theorem integerSection_pullback_app {W : EtaleOpen X} {V : EtaleOpen Y}
    (g : V ⟶ SiteMap.obj f W) :
    (integerSection ((pullbackIntegers f).hom ≫ (inverseImage f).map a)).app (op V) =
      (integerSection a).app (op W) ≫ ((siteAdjunction f _).unit.app F).hom.app (op W) ≫
        ((inverseImage f).obj F).obj.map g.op := by
  let G := (inverseImage f).obj F
  let b := (pullbackIntegers f).hom ≫ (inverseImage f).map a
  let c : Cone G.obj := ⟨(AddCommGrpCat.of (ULift.{u + 1} ℤ)), integerSection b⟩
  exact (c.w g.op).symm.trans ((congrArg (· ≫ G.obj.map g.op)
    (NatTrans.congr_app (integerSection_pullback f a) (op W))).trans (Category.assoc _ _ _))

end EtaleHomotopy

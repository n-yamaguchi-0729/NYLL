/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoHomAppPullbackLocalSectionToUnitSection

/-! # Conjugation by the pullback unit isomorphism -/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Conjugation commutes with evaluation on every pulled-back function,
on arbitrary opens and for arbitrary endomorphisms of the unit. -/
theorem pullbackUnit_conjugate_apply {X Y : Scheme.{u}} (p : X ⟶ Y)
    (a : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) (U : Y.Opens) (r : Γ(Y, U)) :
    ((pullbackUnitIso p).inv ≫ (pullback p).map a ≫ (pullbackUnitIso p).hom).app
        (p ⁻¹ᵁ U) (toUnitSection _ (p.app U r)) =
      toUnitSection _ (p.app U (ofUnitSection U (a.app U (toUnitSection U r)))) := by
  erw [Hom.comp_app, ConcreteCategory.comp_apply, pullbackUnitIso_inv_app_image,
    Hom.comp_app, ConcreteCategory.comp_apply, ← pullbackLocalSection_app]
  exact pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection p U
    (ofUnitSection U (a.app U (toUnitSection U r)))

theorem pullbackUnitIso_conj_app_top_one_eq_appTop
    {S S' : Scheme.{u}} (p : S' ⟶ S)
    (e : SheafOfModules.unit S.ringCatSheaf ≅ SheafOfModules.unit S.ringCatSheaf) :
    ((((Scheme.Modules.pullbackUnitIso p).symm ≪≫ (Scheme.Modules.pullback p).mapIso e ≪≫
          Scheme.Modules.pullbackUnitIso p :
            SheafOfModules.unit S'.ringCatSheaf ≅ SheafOfModules.unit
              S'.ringCatSheaf)).hom.val.app (op ⊤)).hom
        (1 : S'.presheaf.obj (op ⊤)) =
      p.appTop.hom ((e.hom.val.app (op ⊤)).hom (1 : S.presheaf.obj (op ⊤))) := by
  have h := pullbackUnit_conjugate_apply p e.hom ⊤ 1
  rw [map_one] at h
  exact h

end AlgebraicGeometry.Scheme.Modules
